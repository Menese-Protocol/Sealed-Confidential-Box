use num_bigint::{BigInt, RandBigInt};
use num_integer::Integer;
use std::time::Instant;
fn main(){
  let mut rng=rand::thread_rng();
  let a:BigInt=rng.gen_biguint(1168).into(); let b:BigInt=rng.gen_biguint(1166).into();
  let n=500;
  let s=Instant::now(); for _ in 0..n { std::hint::black_box(a.extended_gcd(&b)); } println!("extended_gcd 1168-bit: {:.1} us", s.elapsed().as_secs_f64()*1e6/n as f64);
  let s=Instant::now(); for _ in 0..n { std::hint::black_box(a.gcd(&b)); } println!("gcd only 1168-bit:     {:.1} us", s.elapsed().as_secs_f64()*1e6/n as f64);
  let s=Instant::now(); for _ in 0..n*10 { std::hint::black_box(&a*&b); } println!("mul 1168x1166:         {:.2} us", s.elapsed().as_secs_f64()*1e6/(n*10) as f64);
  let c:BigInt=&a*&b; let s=Instant::now(); for _ in 0..n*10 { std::hint::black_box(c.div_floor(&b)); } println!("div 2334/1166:         {:.2} us", s.elapsed().as_secs_f64()*1e6/(n*10) as f64);
}
