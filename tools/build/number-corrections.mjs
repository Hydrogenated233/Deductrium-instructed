// Keep the course's stable task IDs. Reject an unreviewed change upstream.
export const numberCorrections = new Map([
    [2788, [
        "$x@Z,$y@Z,$z@Z,~$z=+0⊢Q(($x,$y))=Q(($x*$z,$y*$z))",
        "$x@Z,$y@Z,$z@Z,~$z=+0,~$y=+0⊢Q(($x,$y))=Q(($x*$z,$y*$z))"]],
    [2791, [
        "x1a@Z,x2a@Z\\{+0},x1b@Z,x2b@Z\\{+0},y1a@Z,y2a@Z\\{+0},y1b@Z,y2b@Z\\{+0},Q((x1a,x2a))=Q((x1b,x2b)),Q((y1a,y2a))=Q((y1b,y2b))⊢ Q((x1a*y2a+x2a*y2a, x2a*y2a))=Q((x1b*y2b+x2b*y2b, x2b*y2b))",
        "x1a@Z,x2a@Z\\{+0},x1b@Z,x2b@Z\\{+0},y1a@Z,y2a@Z\\{+0},y1b@Z,y2b@Z\\{+0},Q((x1a,x2a))=Q((x1b,x2b)),Q((y1a,y2a))=Q((y1b,y2b))⊢ Q((x1a*y2a+x2a*y1a, x2a*y2a))=Q((x1b*y2b+x2b*y1b, x2b*y2b))"]],
    [2802, [
        "$x@N, $y@N, $x>=$y ⊢Q((Z($x,0),Z($y,0))) >= 0q",
        "$x@N, $y@N, $x>=$y, ~$y=0 ⊢Q((Z(($x,0)),Z(($y,0)))) >= 0q"]],
    [2808, [
        "Vx:Vy:((x@Q&~x<=0&y@Q&~y<=0)>x>=y > 1q/x<=1q/y)",
        "Vx:Vy:((x@Q&~x<=0q&y@Q&~y<=0q)>x>=y > 1q/x<=1q/y)"]],
    [2814, [
        "Vp:((Prime(p)&p>=2) > ~Ex:(x@Q & x*x= Q(Z(p,0),+1)))",
        "Vp:((Prime(p)&p>=2) > ~Ex:(x@Q & x*x= Q((Z((p,0)),+1))))"]],
    [2836, [
        "x@R, y@R, x>=0r, y>=0r ⊢{z@Q|~Em:En:(m@Q\\x&n@Q\\y&z=m*n)}@R",
        "x@R, y@R, x>=0r, y>=0r ⊢{z@Q|(~0q<=z|Em:En:(m@x&n@y&0q<=m&0q<=n&~m*n<=z))}@R"]],
    [2849, [
        "Va:((a@Pow(R)&~a={}) > Vx:(x@a>x<=Union(a)))",
        "Va:((a@Pow(R)&~a={}) > Vx:(x@a>x<Union(a)))"]],
    [2850, [
        "Va:a<R&~a={}&Eu:(u@R&Vx:(x@a>x<=u))>Union(a)@R",
        "Va:(a<R&~a={}&Eu:(u@R&Vx:(x@a>x<=u))>Union(a)@R)"]],
    [2853, [
        "Cauchy({(n,Q(+1,Z(n+1,0)))|n@N})",
        "Cauchy({(n,Q((+1,Z((n+1,0)))))|n@N})"]],
    [2855, [
        "Vx:(Cauchy(x)>Cauchy2R(x)@R)&Vr:(r@R>Ex:(Cauchy(x)&Cauchy2R(x)=r))",
        "Vx:((Cauchy(x)&Rising(x))>Cauchy2R(x)@R)&Vr:(r@R>Ex:(Cauchy(x)&Rising(x)&Cauchy2R(x)=r))"]],
]);

export function courseTarget(line,target){
    const change=numberCorrections.get(line);
    if(!change)return target;
    if(change[0]!==target)throw Error('题面有变化，请复核第 '+line+' 行');
    return change[1];
}
