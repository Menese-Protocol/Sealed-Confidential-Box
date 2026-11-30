use num_bigint::{BigInt, RandBigInt};
use std::time::Instant;
use tsr_cl::{fixed, lehmer};
fn main(){
  let mut rng=rand::thread_rng();
  let v:Vec<(BigInt,BigInt)>=(0..200).map(|_|{let a:BigInt=rng.gen_biguint(1168).into(); let b:BigInt=rng.gen_biguint(1166).into(); if a>b {(a,b)} else {(b,a)}}).collect();
  let z=BigInt::from(0);
  fixed::STAT_BATCH.store(0,std::sync::atomic::Ordering::Relaxed); fixed::STAT_STEPS.store(0,std::sync::atomic::Ordering::Relaxed); fixed::STAT_SINGLE.store(0,std::sync::atomic::Ordering::Relaxed);
  for (a,b) in &v { fixed::euclid01(a,b,&z); }
  let (nb,ns,n1)=(fixed::STAT_BATCH.load(std::sync::atomic::Ordering::Relaxed),fixed::STAT_STEPS.load(std::sync::atomic::Ordering::Relaxed),fixed::STAT_SINGLE.load(std::sync::atomic::Ordering::Relaxed));
  println!("per xgcd: {:.1} batches, {:.1} steps/batch, {:.1} single steps", nb as f64/200.0, ns as f64/nb as f64, n1 as f64/200.0);
  for rep in 0..3 {
    let s=Instant::now(); for (a,b) in &v { std::hint::black_box(fixed::euclid01(a,b,&z)); } let tf=s.elapsed().as_secs_f64()*1e6/200.0;
    let s=Instant::now(); for (a,b) in &v { std::hint::black_box(lehmer::euclid(a.clone(),b.clone(),z.clone(),BigInt::from(1),&z)); } let tb=s.elapsed().as_secs_f64()*1e6/200.0;
    println!("rep {rep}: full 1168-bit xgcd: fixed {tf:.2} us | bigint-lehmer {tb:.2} us | ratio {:.1}x", tb/tf);
  }
}
