export const earlyTypeStatementLayouts = {
  1026: [
    "Sf:nat->Bool,",
    "(eq (f 0) 0b) X",
    "(Pn:nat,eq (f (succ n)) 1b)",
  ],
  1039: [
    "Sf:nat->nat,",
    "(eq (f 0) 0) X",
    "(Pn:nat,eq (f(succ n)) n)",
  ],
  1106: [
    "Pa:U,List a ~= ",
    "Wx:True+a,ind_Sum (Lx:True+a,U)(Lx:True,False) (Lx:a,True) x",
  ],
  1138: [
    "Pa:U,Pb:U,Px:a,Py:a,Pf:a->b,Pp:x=y,",
    "(apd f p)=((transconst p (f x))*(ap f p))",
  ],
  1139: [
    "Pa:U,Pb:U,Px:a,Py:a,Pf:a->b,Pp:x=y,",
    "((inveq (transconst p (f x)))*(apd f p))=(ap f p)",
  ],
  1173: [
    "Px:Bool=Bool,",
    "pair (Lx:U.Bool=x) Bool x = pair (Lx:U.Bool=x) Bool rfl",
  ],
  1176: [
    "Pa:U,Pb:U,Px1:a,Px2:a,Py1:b,Py2:b,",
    "(x1,y1)=(x2,y2) ~= ((x1=x2)X(y1=y2))",
  ],
  1203: [
    "Pa:U,Pb:a->U,Pm:Sx:a,b x,Pn:Sx:a,b x,",
    "Pp:pr0 m=pr0 n,",
    "trans b p (prd1 m) = (prd1 n) -> m = n",
  ],
  1206: [
    "pair (Lx:S1.base=x) base (refl base)",
    " = pair (Lx:S1.base=x) base loop",
  ],
  1217: [
    "Sf:Z->Z->Z,Px:Z.Py:Z,",
    "(f x (succZ y) = succZ (f x y))X",
    "(f (succZ x) y = succZ (f x y))",
  ],
  1242: [
    "Sf:Z->Z->Z,Px:Z.Py:Z,",
    "(f x (succZ y) = addZ (f x y) x)X",
    "(f (succZ x) y = addZ (f x y) y)",
  ],
  1257: [
    "Sf:Z->base=base,Px:Z,",
    "(f (succZ x)=loop*(f x))X",
    "(f (predZ x)=(inveq loop)*(f x))",
  ],
  1271: [
    "Sf:S1->U,Sp:f base = Z,",
    "trans (Lx:U.x->x) p (trans f loop) = succZ",
  ],
  1292: [
    "Pa:U,Pb:U,Pf:a->b,Pg:a->b,Pm:f=g,",
    "fnext (Lx:a.inveq (happly m x)) = inveq m",
  ],
  1293: [
    "Pa:U,Pb:U,Pf:a->b,Pg:a->b,Ph:a->b,Pm:f=g,Pn:g=h,",
    "fnext (Lx:a.(happly m x)*(happly n x)) = m*n",
  ],
  1303: [
    "Pa:U,Px:a,",
    "Pm:refl x=refl x,Pn:refl x=refl x,",
    "m*n = n*m",
  ],
  1314: [
    "Pa:U,Px:a,Py:a,Pz:a,",
    "Pp:x=y,Pq:x=y,Pr:y=z,Ps:y=z,",
    "Pm:p=q, Pn:r=s,",
    "p*r = q*s",
  ],
  1337: [
    "Pa:U,Px:a,Py:a,Pm:x=y,Pn:x=y,",
    "Pb:a->U, (m=n)->Pu:b x,",
    "trans b m u = trans b n u",
  ],
  1339: [
    "Pa:U,Px:a,Py:a,Pm:x=y,Pn:x=y,",
    "Pb:a->U,Pf:Px:a,b x,Pr:m=n,",
    "(apd f m)=(trans2 b r (f x))*(apd f n)",
  ],
  1377: [
    "Pa:U,Pb:U,Pf:a->[[b]],",
    "Sg:[[a]]->[[b]],",
    "Px:a, g[x] = f x",
  ],
  1383: [
    "Pa:U,Pb:a->U,isSet a->(Px:a,isProp (b x))->",
    "(Px:a,not (not(b x)))~=(not (not Px:a,b x))",
  ],
};
