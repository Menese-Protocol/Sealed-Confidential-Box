use num_bigint::BigUint;
use tsr_cl::setup::*;
use tsr_cl::Ctx;
fn main(){
  let ell=BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",16).unwrap();
  let s=ClSetup::generate(&ell,128,b"tsr-prototype-v1");
  let ctx=Ctx::new(s.delta_q.clone());
  let (g2,p)=hash_to_gq(&ctx,&s.q,b"tsr-prototype-v1",b"tsr-cl-generator-g2");
  println!("{}\n{}\n{}\n{}\n{}\n{}\n{}\n{}", s.delta_q, s.q, p, g2.a, g2.b, g2.c, s.g.a, s.g.b);
}
