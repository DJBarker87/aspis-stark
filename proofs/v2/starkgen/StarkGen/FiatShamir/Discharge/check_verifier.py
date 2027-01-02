"""Run the unmodified release prove_air verifier on all TestCases.lean inputs."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

D = Path(__file__).resolve().parent
FIX = D / "fixtures"


def verify(exe, air, public, proof, label, expected):
    result = subprocess.run([exe, "verify", air, public, proof], capture_output=True)
    got = result.returncode == 0
    print(label, str(got).lower(), hashlib.sha256(proof.read_bytes()).hexdigest())
    if got != expected:
        raise RuntimeError(f"{label}: got={got} expected={expected} stderr={result.stderr[:300]!r}")


def mutate_and_verify(exe, air, pub, proof, tmp, cases):
    raw = proof.read_bytes()
    trial = Path(tmp) / "mutated.bin"
    for label, pos, bit in cases:
        data = bytearray(raw)
        data[pos] ^= bit
        trial.write_bytes(data)
        verify(exe, air, pub, trial, label, False)


def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        # 1. Ordinary (disabled mask): Fibonacci (10, 13, 21)
        air, pub, proof = (FIX / ("fibonacci" + ext) for ext in ("", ".public", ".proof"))
        verify(exe, air, pub, proof, "fib_n10_b13_q21", True)
        n = len(proof.read_bytes())
        mutate_and_verify(exe, air, pub, proof, tmp, [
            (f"fib-flip-{k}", (k * 104729) % n, 1 << (k % 8))
            for k in (0, 9, 4, 1, 32)
        ])

        # 2. Declared compact mask: Payment v2
        air, pub, proof = (FIX / ("payment-compact." + ext) for ext in ("air", "public", "proof"))
        verify(exe, air, pub, proof, "payment_v2_compact", True)
        n = len(proof.read_bytes())
        mutate_and_verify(exe, air, pub, proof, tmp, [
            ("pay-flip-header", 0, 1),
            ("pay-flip-semantic", 1000, 2),
            ("pay-flip-opening", 10000, 4),
            ("pay-flip-merkle", 40000, 8),
            ("pay-flip-geometry", n - 40, 16),
        ])

        # 3. Built-in prefix mask: Masked Fibonacci (10, 13, 21)
        air, pub, proof = (FIX / ("masked-fib." + ext) for ext in ("air", "public", "proof"))
        verify(exe, air, pub, proof, "masked_fib_n10_b13_q21", True)
        n = len(proof.read_bytes())
        mutate_and_verify(exe, air, pub, proof, tmp, [
            ("mfib-flip-header", 0, 1),
            ("mfib-flip-semantic", 1000, 2),
            ("mfib-flip-opening", 10000, 4),
            ("mfib-flip-merkle", 40000, 8),
            ("mfib-flip-geometry", n - 40, 16),
        ])


if __name__ == "__main__":
    main(sys.argv[1])
