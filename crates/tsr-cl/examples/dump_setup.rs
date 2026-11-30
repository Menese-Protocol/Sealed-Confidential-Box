use num_bigint::BigUint;
use tsr_cl::setup::ClSetup;
fn main(){
  let ell=BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",16).unwrap();
  let s=ClSetup::generate(&ell,128,b"tsr-prototype-v1");
  println!("{}\n{}\n{}\n{}\n{}\n{}", s.delta_q, s.q, s.g.a, s.g.b, s.g.c, s.r_bits);
}
