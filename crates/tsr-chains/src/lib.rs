//! Chain programs on Threshold Secret Registers. Curves supplied to the generic engine.
pub mod monero;
use curve25519_dalek::{constants::ED25519_BASEPOINT_POINT as B, EdwardsPoint, Scalar};
use num_bigint::BigUint;
use tsr_cl::registers::Curve;

pub struct Ed25519;
pub fn ell() -> BigUint {
    BigUint::parse_bytes(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed", 16).unwrap()
}
pub fn sc(k: &BigUint) -> Scalar {
    let mut b = [0u8; 32];
    let v = (k % ell()).to_bytes_le();
    b[..v.len()].copy_from_slice(&v);
    Scalar::from_bytes_mod_order(b)
}
pub fn big(s: &Scalar) -> BigUint { BigUint::from_bytes_le(s.as_bytes()) }
impl Curve for Ed25519 {
    type P = EdwardsPoint;
    fn q() -> BigUint { ell() }
    fn g_mul(k: &BigUint) -> EdwardsPoint { sc(k) * B }
    fn mul(p: &EdwardsPoint, k: &BigUint) -> EdwardsPoint { p * sc(k) }
    fn add(a: &EdwardsPoint, b: &EdwardsPoint) -> EdwardsPoint { a + b }
    fn neg(a: &EdwardsPoint) -> EdwardsPoint { -a }
    fn identity() -> EdwardsPoint { EdwardsPoint::default() }
    fn enc(p: &EdwardsPoint) -> Vec<u8> { p.compress().to_bytes().to_vec() }
}
