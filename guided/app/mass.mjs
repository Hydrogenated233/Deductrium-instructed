export function mass(value,decimals=1){
  for(const [unit,scale] of [['kg',1e9],['g',1e6],['mg',1000]]){
    if(value>=scale&&value%(scale/(10**decimals))===0)return (value/scale).toLocaleString('zh-CN')+' '+unit;
  }
  return value.toLocaleString('zh-CN')+' µg';
}
