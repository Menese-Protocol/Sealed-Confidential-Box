//! End-to-end simulated unseal (all node work done in this process, sequentially): happy path vs fallback.
use std::time::Instant;
use tsr_chains::*;
use tsr_cl::registers::*;
use tsr_cl::robust::*;
fn main() {
    let subnet = Subnet::<Ed25519>::new(13, b"tsr-unseal-cost");
    let robust = Robust::new(&subnet);
    let reg = subnet.seal();
    for (name, bh) in [("happy path (all honest)", Behaviour::default()),
                       ("fallback (8 corrupt nodes)", Behaviour { corrupt: (1..=8).collect(), ..Default::default() })] {
        let mut best = f64::MAX; let mut last = None;
        for _ in 0..3 { let t = Instant::now(); let u = robust.unseal_with(&reg, &bh).unwrap(); best = best.min(t.elapsed().as_secs_f64()); last = Some(u); }
        let u = last.unwrap();
        println!("{name:28}: {:.2} s total for the subnet | optimistic {} | proofs made {} checked {} | blamed {:?}",
            best, u.optimistic, u.proofs_made, u.proofs_checked, u.blamed);
    }
}
