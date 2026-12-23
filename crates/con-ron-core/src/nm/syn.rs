//! Syntactic identity of readbacks: two values denote the same term (up to level
//! equivalence), decided by walking closures in lockstep without forcing or interning.
use super::*;

#[derive(Clone, Copy)]
pub enum S {
    V(u32),
    C(u32, u32, u32), // node, frame, number of local binders passed
}

impl Nm {
    #[inline]
    fn syn_norm(&self, mut s: S) -> S {
        loop {
            match s {
                S::V(v) => {
                    let x = &self.vals[v as usize];
                    if x.tag == V_THUNK || x.tag == V_LAM || x.tag == V_PI {
                        return S::C(x.a, x.b, 0);
                    }
                    return s;
                }
                S::C(n, f, k) => {
                    let nd = &self.nd[n as usize];
                    if nd.tag == N_BVAR && nd.a >= k {
                        let v = self.fr_lookup(f, nd.a - k);
                        if v == 0 {
                            return s;
                        }
                        s = S::V(v);
                        continue;
                    }
                    return s;
                }
            }
        }
    }

    pub fn syn_eq(&mut self, a: u32, b: u32) -> bool {
        self.syn_budget = self.syn_limit;
        cnt!(self, syn_try);
        let r = self.syn_go(S::V(a), S::V(b));
        if r {
            cnt!(self, syn_ok);
        } else if self.syn_budget == 0 {
            cnt!(self, syn_giveup);
        }
        r
    }

    fn syn_go(&mut self, a: S, b: S) -> bool {
        if self.syn_budget == 0 {
            return false;
        }
        self.syn_budget -= 1;
        let a = self.syn_norm(a);
        let b = self.syn_norm(b);
        match (a, b) {
            (S::V(x), S::V(y)) => {
                if x == y {
                    return true;
                }
                if self.sw_uf != 0 && self.find(x) == self.find(y) {
                    return true;
                }
                let (vx, vy) = (self.vals[x as usize], self.vals[y as usize]);
                if vx.tag != vy.tag {
                    return false;
                }
                let r = match vx.tag {
                    V_APP => {
                        let mut ok = vx.nargs == vy.nargs && self.syn_go(S::V(vx.head), S::V(vy.head));
                        let mut j = 0u32;
                        while ok && j < vx.nargs as u32 {
                            ok = self.syn_go(S::V(self.sp[(vx.a + j) as usize]), S::V(self.sp[(vy.a + j) as usize]));
                            j += 1;
                        }
                        ok
                    }
                    V_PROJ => vx.a == vy.a && vx.head == vy.head && self.syn_go(S::V(vx.b), S::V(vy.b)),
                    V_CONST => vx.a == vy.a && self.lvs_eq(vx.b, vy.b),
                    V_SORT => self.lv_eq(vx.a, vy.a),
                    _ => false,
                };
                if r && self.sw_uf != 0 {
                    self.union(x, y);
                }
                r
            }
            (S::C(n, f, k), S::C(m, g, j)) => {
                if n == m && f == g && k == j {
                    return true;
                }
                let (x, y) = (self.nd[n as usize], self.nd[m as usize]);
                if x.tag != y.tag {
                    return false;
                }
                match x.tag {
                    N_BVAR => x.a == y.a && k == j,
                    N_SORT => {
                        let l1 = self.linst(x.a, self.fw[f as usize]);
                        let l2 = self.linst(y.a, self.fw[g as usize]);
                        self.lv_eq(l1, l2)
                    }
                    N_CONST => {
                        if x.a != y.a {
                            return false;
                        }
                        let l1 = self.lsinst(x.b, self.fw[f as usize]);
                        let l2 = self.lsinst(y.b, self.fw[g as usize]);
                        self.lvs_eq(l1, l2)
                    }
                    N_NAT | N_BIG | N_STR | N_BYTES => x.a == y.a,
                    N_APP => self.syn_go(S::C(x.a, f, k), S::C(y.a, g, j)) && self.syn_go(S::C(x.b, f, k), S::C(y.b, g, j)),
                    N_LAM | N_PI => {
                        self.syn_go(S::C(x.a, f, k), S::C(y.a, g, j)) && self.syn_go(S::C(x.b, f, k + 1), S::C(y.b, g, j + 1))
                    }
                    N_LET => {
                        self.syn_go(S::C(x.a, f, k), S::C(y.a, g, j))
                            && self.syn_go(S::C(x.b, f, k), S::C(y.b, g, j))
                            && self.syn_go(S::C(x.c, f, k + 1), S::C(y.c, g, j + 1))
                    }
                    N_PROJ => x.a == y.a && x.c == y.c && self.syn_go(S::C(x.b, f, k), S::C(y.b, g, j)),
                    _ => false,
                }
            }
            (S::C(n, f, k), S::V(y)) => self.syn_mixed(n, f, k, y),
            (S::V(x), S::C(m, g, j)) => self.syn_mixed(m, g, j, x),
        }
    }

    fn syn_mixed(&mut self, n: u32, f: u32, k: u32, y: u32) -> bool {
        let x = self.nd[n as usize];
        let vy = self.vals[y as usize];
        match (x.tag, vy.tag) {
            (N_APP, V_APP) => {
                // the node's spine against the value's: same length, head against head
                let mut m = n;
                let mut j = vy.nargs as u32;
                while j > 0 {
                    let xn = self.nd[m as usize];
                    if xn.tag != N_APP || !self.syn_go(S::C(xn.b, f, k), S::V(self.sp[(vy.a + j - 1) as usize])) {
                        return false;
                    }
                    m = xn.a;
                    j -= 1;
                }
                self.syn_go(S::C(m, f, k), S::V(vy.head))
            }
            (N_CONST, V_CONST) => {
                if x.a != vy.a {
                    return false;
                }
                let l1 = self.lsinst(x.b, self.fw[f as usize]);
                self.lvs_eq(l1, vy.b)
            }
            (N_SORT, V_SORT) => {
                let l1 = self.linst(x.a, self.fw[f as usize]);
                self.lv_eq(l1, vy.a)
            }
            (N_NAT, V_NAT) | (N_BIG, V_BIG) | (N_STR, V_STR) | (N_BYTES, V_BYTES) => x.a == vy.a,
            (N_PROJ, V_PROJ) => x.a == vy.a && x.c == vy.head && self.syn_go(S::C(x.b, f, k), S::V(vy.b)),
            _ => false,
        }
    }
}
