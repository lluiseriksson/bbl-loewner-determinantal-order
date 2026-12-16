"""
Adversarial test suite and AST (0,0,0) / constant-parity verifier for:
Complete Resolution of Borcea-Branden-Liggett (JAMS 2009) Question 4.1.
Author: Lluis Eriksson
"""

import ast
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parent.parent
VERIFY_ZERO_FLOAT = REPO_ROOT / "verify" / "verify_zero_float.py"
HP_CHECK = REPO_ROOT / "verify" / "hp_check.py"
MANIFEST_PATH = REPO_ROOT / "verify" / "exact_manifest.json"
PAPER_TEX = REPO_ROOT / "paper" / "main.tex"


def test_ast_zero_float_audit():
    """Verify verify_zero_float.py has AST (0,0,0): 0 floats, 0 float calls, 0 float libs."""
    src = VERIFY_ZERO_FLOAT.read_text(encoding="utf-8")
    tree = ast.parse(src)

    forbidden_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "evalf"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_modules:
                forbidden_imports += 1

    assert (float_literals, float_calls, forbidden_imports) == (0, 0, 0), (
        f"AST (0,0,0) violation: {(float_literals, float_calls, forbidden_imports)}"
    )


def test_verify_zero_float_runs_cleanly():
    """Run exact Q / Gaussian-integer verifier and check manifest integrity."""
    res = subprocess.run(
        [sys.executable, str(VERIFY_ZERO_FLOAT)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "VERIFY_ZERO_FLOAT_ALL_PASS" in res.stdout
    assert MANIFEST_PATH.exists()
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["theorem2_fibers"]["c4_leading_minors"] == [4, 15, 52, 161]
    assert manifest["theorem2_fibers"]["c4_det_I_plus_C4"] == 476
    assert manifest["theorem2_fibers"]["c5_leading_minors"] == [4, 15, 52, 193, 660]
    assert manifest["theorem3_tunneling"]["uniform_bounds"]["worst"] == "-41/75"
    assert manifest["theorem3_tunneling"]["all_n_ge_4_symbolic_rigidity_verified"] is True
    assert manifest["theorem_n3_real_complex_split"]["real_sign_max_lambda_min"] == -1
    assert manifest["theorem_n3_real_complex_split"]["complex_rank1_rescue_verified"] is True


def test_adversarial_n3_real_vs_complex_split():
    """Verify A_3, B_3 real sign obstruction = -1 vs complex cube-root-of-unity rank-1 rescue."""
    mp.mp.dps = 50
    A3 = mp.matrix([[2, 1, 1], [1, 2, 1], [1, 1, 2]])
    B3 = mp.matrix([[3, 1, 1], [1, 3, -1], [1, -1, 3]])
    # Every real sign matrix S in {+-1}^3 gives lambda_min(B3 - S A3 S) <= -1
    best_real = mp.mpf("-1e9")
    for s0 in (1, -1):
        for s1 in (1, -1):
            for s2 in (1, -1):
                s = [s0, s1, s2]
                D = mp.matrix([[B3[i, j] - s[i] * A3[i, j] * s[j] for j in range(3)] for i in range(3)])
                eigs, _ = mp.eigh(D)
                if min(eigs) > best_real:
                    best_real = min(eigs)
    assert abs(best_real - mp.mpf(-1)) < mp.mpf("1e-45")

    # Complex diagonal unitary U_+ = diag(1, e^{i pi/3}, e^{-i pi/3}) gives rank-1 PSD
    w = mp.exp(mp.mpc(0, mp.pi / 3))
    u = [mp.mpf(1), w, mp.conj(w)]
    Dc = mp.matrix([[B3[i, j] - u[i] * A3[i, j] * mp.conj(u[j]) for j in range(3)] for i in range(3)])
    eigs_c, _ = mp.eigh(Dc)
    assert abs(eigs_c[0]) < mp.mpf("1e-45")
    assert abs(eigs_c[1]) < mp.mpf("1e-45")
    assert abs(eigs_c[2] - mp.mpf(3)) < mp.mpf("1e-45")


def test_hp_check_runs_cleanly():
    """Run 50-digit mpmath high-precision verifier."""
    res = subprocess.run(
        [sys.executable, str(HP_CHECK)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def _find_upper_half_plane_zero_n2(a1, a2, al, b1, b2, be, z1_val, z2_val):
    """Evaluate z3 = -f_B(z1,z2)/f_A(z1,z2) for 2x2 determinantal polynomials."""
    dA = a1 * a2 - al**2
    dB = b1 * b2 - be**2
    fA = 1 + a1 * z1_val + a2 * z2_val + dA * z1_val * z2_val
    fB = 1 + b1 * z1_val + b2 * z2_val + dB * z1_val * z2_val
    return -fB / fA


def test_adversarial_n2_lower_and_upper_bound_sharpness():
    """
    Negative control for Theorem 1(a):
    Violating EITHER (|al|-|be|)^2 <= u*v OR u*v <= (|al|+|be|)^2 destroys f_A << f_B
    by producing an explicit zero (z1, z2, z3) in H^3 of f_B + z3*f_A.
    """
    mp.mp.dps = 50

    # Case 1: Violate lower bound (|al|-|be|)^2 <= u*v
    # a1=2, a2=2, al=0 -> A=2I; b1=3, b2=3, be=2 -> B has det=5>0; u=1, v=1, u*v=1 < (0-2)^2=4
    a1, a2, al = mp.mpf(2), mp.mpf(2), mp.mpf(0)
    b1, b2, be = mp.mpf(3), mp.mpf(3), mp.mpf(2)
    # Solve W_1(x2) < 0: x2 in real line where f_B/f_A has negative derivative wrt x1,
    # then perturb into H^2.
    # For x1 = -1/2, x2 = 1/2: check f_B(z1,z2) + z3 f_A(z1,z2) = 0 with Im(z1),Im(z2),Im(z3) > 0
    found_lower = False
    for r1 in [mp.mpf("-0.4"), mp.mpf("-0.5"), mp.mpf("-0.6")]:
        for r2 in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("-0.3")]:
            z1 = mp.mpc(r1, mp.mpf("0.01"))
            z2 = mp.mpc(r2, mp.mpf("0.01"))
            z3 = _find_upper_half_plane_zero_n2(a1, a2, al, b1, b2, be, z1, z2)
            if z3.imag > mp.mpf("1e-6"):
                found_lower = True
                break
        if found_lower:
            break
    assert found_lower, "Expected H^3 zero when violating Theorem 1(a) lower bound"

    # Case 2: Violate upper bound u*v <= (|al|+|be|)^2 (even though A <= B!)
    # A = I (al=0), B = 4*I (be=0): A <= B holds, u=3, v=3, u*v=9 > (0+0)^2=0 -> f_A !<< f_B
    a1, a2, al = mp.mpf(1), mp.mpf(1), mp.mpf(0)
    b1, b2, be = mp.mpf(4), mp.mpf(4), mp.mpf(0)
    # f_A = (1+z1)(1+z2), f_B = (1+4z1)(1+4z2).
    # Take z1 = -0.4 + 0.05i, z2 = -0.4 + 0.05i:
    # arg((1+4z)/(1+z)) for z = -0.4+0.05i: 1+4z = -0.6+0.2i (arg ~ 2.82), 1+z = 0.6+0.05i (arg ~ 0.08)
    # quotient has arg ~ 2.74, square has arg ~ 5.48 mod 2pi = -0.80, so -f_B/f_A has arg ~ pi-0.80 > 0 -> Im > 0!
    z1 = mp.mpc(mp.mpf("-0.4"), mp.mpf("0.05"))
    z2 = mp.mpc(mp.mpf("-0.4"), mp.mpf("0.05"))
    z3 = _find_upper_half_plane_zero_n2(a1, a2, al, b1, b2, be, z1, z2)
    assert z3.imag > mp.mpf("0.1"), f"Expected H^3 zero for I << 4I violation, got z3={z3}"


def test_adversarial_c4_perturbation_breaks_principal_minors():
    """
    Negative control for Theorem 2(b):
    Perturbing the (0,2) entry of C_4, C_4tilde from 1 to 2 breaks the rank-1 off-diagonal
    block C_4[{0,1},{2,3}] and strictly separates det(C_4) from det(C_4tilde).
    """
    I = sp.I
    C4_pert = sp.Matrix([
        [4, 1, 2, 1],
        [1, 4, I, I],
        [2, -I, 4, I],
        [1, -I, -I, 4],
    ])
    C4t_pert = sp.Matrix([
        [4, 1, 2, 1],
        [1, 4, I, I],
        [2, -I, 4, -I],
        [1, -I, I, 4],
    ])
    assert sp.expand(C4_pert.det() - C4t_pert.det()) != 0


def test_adversarial_theorem4_disconnected_vs_connected():
    """
    Negative control for Theorem 4 (Infinitesimal Loewner Rigidity & Connectedness Dichotomy):
    1. Disconnected A = A1 (+) A2 admits an explicit indefinite symmetric H in K_inf(A).
    2. Connected path-graph A rejects an indefinite H via an explicit Z in H^n_diag.
    """
    mp.mp.dps = 50

    # 1. Disconnected 4x4: two 2x2 blocks
    A_disc = mp.matrix([
        [3, 1, 0, 0],
        [1, 3, 0, 0],
        [0, 0, 3, 1],
        [0, 0, 1, 3],
    ])
    # Indefinite symmetric H with zero diagonal blocks and nonzero cross-block
    H_indef = mp.matrix([
        [0, 0, 1, 0],
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    # Check eigenvalues of H_indef are {-1, 0, 0, +1} (strictly indefinite)
    eigs_H, _ = mp.eigh(H_indef)
    assert min(eigs_H) < mp.mpf("-0.5")

    # Yet Im Tr((Z^{-1} + A_disc)^{-1} H_indef) == 0 for arbitrary Z in H^4_diag
    for zs in [
        [mp.mpc(1, 2), mp.mpc(-3, 1), mp.mpc(0.5, 4), mp.mpc(-1, 0.7)],
        [mp.mpc(-2, 0.3), mp.mpc(4, 1.1), mp.mpc(-0.2, 0.5), mp.mpc(2, 3)],
    ]:
        M = mp.matrix(A_disc)
        for k in range(4):
            M[k, k] += 1 / zs[k]
        R = M**-1
        val = sum(R[i, j] * H_indef[j, i] for i in range(4) for j in range(4))
        assert abs(val.imag) < mp.mpf("1e-45")

    # 2. Connected 4x4 path graph P_4: A_conn = 4I + adj(P_4), strictly PD and irreducible
    A_conn = mp.matrix([
        [4, 1, 0, 0],
        [1, 4, 1, 0],
        [0, 1, 4, 1],
        [0, 0, 1, 4],
    ])
    # Same indefinite H_indef has v^T H_indef v = -2 < 0 for v = (1, 0, -1, 0)
    # Choose w = (1, 1e-4, -1, 1e-4) -> v_eff ~ (1, 0, -1, 0) using Theorem 4 Kirchhoff construction:
    # x_k = -(A w)_k / w_k, z_k^{-1} = x_k + i*eps*w_k^{-2}? Wait: Z in H^n => Im(z_k) > 0 => Im(z_k^{-1}) < 0!
    # So z_k^{-1} = x_k - i*delta / w_k^2 (with delta > 0) gives Z^{-1} + A = (A + diag(x)) - i*delta*D,
    # Wait: (A + diag(x)) w = 0, so ((A+diag(x)) - i*delta*D)^{-1} ~ (i / (delta * w^T D w)) w w^T!
    # Then Im Tr(R H) ~ (1 / (delta * w^T D w)) * (w^T H w) < 0!
    w = [mp.mpf(1), mp.mpf("1e-3"), mp.mpf(-1), mp.mpf("1e-3")]
    Aw = [sum(A_conn[i, j] * w[j] for j in range(4)) for i in range(4)]
    delta = mp.mpf("1e-10")
    M = mp.matrix(A_conn)
    for k in range(4):
        xk = -Aw[k] / w[k]
        zinv_k = mp.mpc(xk, -delta)
        zk = 1 / zinv_k
        assert zk.imag > 0, f"Expected z_{k} in upper half-plane, got {zk}"
        M[k, k] += zinv_k
    R = M**-1
    val = sum(R[i, j] * H_indef[j, i] for i in range(4) for j in range(4))
    assert val.imag < mp.mpf("-1e6"), f"Expected large negative Im Tr(RH), got {val.imag}"


def test_adversarial_uniform_obstruction_dimensions_4_to_8():
    """Verify uniform -41/75 upper bound holds numerically across n=4,5,6,7,8 for sample unitaries."""
    mp.mp.dps = 30
    I = mp.mpc(0, 1)
    C4 = [
        [4, 1, 1, 1],
        [1, 4, I, I],
        [1, -I, 4, I],
        [1, -I, -I, 4],
    ]
    C4t = [
        [4, 1, 1, 1],
        [1, 4, I, I],
        [1, -I, 4, -I],
        [1, -I, I, 4],
    ]
    bound = mp.mpf(-41) / mp.mpf(75)
    for n in [4, 5, 6, 7, 8]:
        eps = mp.mpf(1) / mp.mpf(10 * (n + 11))
        v = [1, 2, 1, 3] + [1] * (n - 4)
        An = mp.zeros(n, n)
        Bn = mp.zeros(n, n)
        for i in range(n):
            for j in range(n):
                c_ij = C4[i][j] if (i < 4 and j < 4) else (4 if i == j else 0)
                ct_ij = C4t[i][j] if (i < 4 and j < 4) else (4 if i == j else 0)
                An[i, j] = c_ij - eps * v[i] * v[j]
                Bn[i, j] = ct_ij + eps * v[i] * v[j]
        # Test several phase vectors
        for phases in [
            [0] * n,
            [mp.pi / 2] * n,
            [k * mp.mpf("0.73") for k in range(n)],
            [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2] + [0] * (n - 4),
        ]:
            u = [mp.exp(I * th) for th in phases]
            for transpose in (False, True):
                D = mp.zeros(n, n)
                for i in range(n):
                    for j in range(n):
                        aij = An[j, i] if transpose else An[i, j]
                        D[i, j] = Bn[i, j] - u[i] * aij * mp.conj(u[j])
                eigs, _ = mp.eigh(D)
                assert min(eigs) <= bound + mp.mpf("1e-20")


def test_paper_branding_and_constant_parity():
    """
    If paper/main.tex exists, verify:
    1. Canonical author branding: 'Lluis Eriksson' with ZERO tilde.
    2. Zero forbidden 'axiom-free' or 'no axioms' claims.
    3. Zero prose em/en-dashes (-- / — / –) outside comments/math/commands/tables.
    4. Exact digit-for-digit presence of key manifest constants in main.tex.
    """
    if not PAPER_TEX.exists():
        pytest.skip("paper/main.tex not yet created")

    text = PAPER_TEX.read_text(encoding="utf-8")
    assert "Lluis Eriksson" in text
    assert "Lluís" not in text
    assert r"Llu\'is" not in text
    assert "axiom-free" not in text.lower()
    assert "no axioms" not in text.lower()
    assert "—" not in text
    assert "–" not in text

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for num in ["161", "476", "660", "193", "599", "601", "11737", "4147", "41", "75", "150"]:
        assert num in text, f"Expected exact constant {num} in paper/main.tex"
    assert manifest["theorem3_tunneling"]["uniform_bounds"]["worst"] == "-41/75"
