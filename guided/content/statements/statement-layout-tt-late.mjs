export const lateTypeStatementLayouts = {
  1444: [
    "Px:nat,Py:nat,",
    "code_nat x y = True ",
    "+code_nat x y = False",
  ],
  1469: [
    "Px:base=base,Py:base=base,",
    "(pair (Lx:S1,x=base) base x ",
    "= pair (Lx:S1,x=base) base y)->(x=y)",
  ],
  1486: [
    "Pf:True->Bool,Pg:Bool->True,",
    "(Px:Bool,f(g x)=0b) ",
    "+ (Px:Bool,f(g x)=1b)",
  ],
  1530: [
    "Pa:U,Pb:U,isProp(a)->isProp(b)->",
    "(a->b)->(b->a)->(a~=b)",
  ],
  1536: [
    "Pa:U,Pb:U,Pf:a->b,",
    "isProp((Sg:b->a,Px:a,x=g(f x))",
    "X(Sh:b->a,Px:b,x=f(h x)))",
  ],
  1630: [
    "Pl1:List nat,Pl2:List nat,",
    "lenList nat (joinList nat l1 l2)",
    "= add (lenList nat l1) (lenList nat l2)",
  ],
  1634: [
    "Pa:U,Pb:a->U,Px:a,Py:a,Pz:a,Pp:x=y,Pq:y=z,Pu:b x,",
    "trans b (p*q) u = trans b q (trans b p u)",
  ],
  1635: [
    "Pa:U,Pb:U,Pc:b->U,Pf:a->b,Px:a,Py:a,",
    "Pp:x=y,Pu:c (f x),",
    "trans (Lx:a.c (f x)) p u = trans c (ap f p) u",
  ],
  1636: [
    "Pa:U,Pc1:a->U,Pc2:a->U,Pf:Px:a,(c1 x)->(c2 x),",
    "Px:a,Py:a,Pp:x=y,Pu:c1 x,",
    "trans c2 p (f x u) = f y (trans c1 p u)",
  ],
  1637: [
    "Pa:U,Pc1:a->U,Pc2:a->U,Px:a,Py:a,Pp:x=y,Pu:(c1 x)X(c2 x),",
    "trans (Lx:a.(c1 x)X(c2 x)) p u ",
    "= (trans c1 p (pr0 u), trans c2 p (pr1 u))",
  ],
  1638: [
    "Pa:U,Px0:a,Px1:a,Px2:a,Pp:x1=x2,Pq:x0=x1,",
    "trans (Lx:a,x0=x) p q = q*p",
  ],
  1640: [
    "Pa:U,Px0:a,Px1:a,Px2:a,Pp:x1=x2,Pq:x1=x0,",
    "trans (Lx:a,x=x0) p q = (inveq p)*q",
  ],
  1642: [
    "Pa:U,Px0:a,Px1:a,Px2:a,Pp:x1=x2,Pq:x1=x1,",
    "trans (Lx:a,x=x) p q = (inveq p)*q*p",
  ],
  1644: [
    "Pa:U,Pb:a->U,Pc:a->U,Pm:a,Pn:a,Pp:m=n,",
    "Pf:(b m)->(c m),",
    "(trans (Lx:a.(b x)->(c x)) p f) ",
    "=Lu:b n.trans (Lx:a.c x) p (f (trans (Lx:a.b x) (inveq p) u))",
  ],
  1654: [
    "Sf:nat->Z,Sg:Z->nat,",
    "Pn:nat,g(f n) = n ",
    "X  (f n) = nat2Z(succ n)",
  ],
  1655: [
    "Sf:nat->Z,Sg:Z->nat,",
    "Pn:nat,g(f n) = n ",
    "X (f 0 = 0Z)",
  ],
  1658: [
    "Sf:Z->Z,Px:Z,",
    "f(succZ x) = predZ(f x) ",
    "X (f 0Z = 0Z)",
  ],
  1676: [
    "Pm:nat,Pn:nat,Sx:nat,",
    "mul x (mul (factorial m) (factorial n)) = factorial (add m n)",
  ],
};
