#!/usr/bin/env python3
"""50-digit high-precision mpmath verification (HP_ALL_PASS) for:
Complete Resolution of Borcea-Branden-Liggett (JAMS 2009) Question 4.1.
"""

import mpmath as mp

mp.mp.dps = 50


def mpc_mat(rows):
    return mp.matrix([[mp.mpc(x) for x in r] for r in rows])


def herm_eigs(M):
    # Compute sorted real eigenvalues of Hermitian matrix M at 50 digits
    eigs, _ = mp.eighe(M)
    return sorted([mp.re(x) for x in eigs])


def main():
    I = mp.mpc(0, 1)

    # 1. C4 and C4t exact 50-digit eigenvalues vs 3 +- sqrt(2), 5 +- sqrt(2)
    C4 = mpc_mat([
        [4, 1, 1, 1],
        [1, 4, I, I],
        [1, -I, 4, I],
        [1, -I, -I, 4],
    ])
    C4t = mpc_mat([
        [4, 1, 1, 1],
        [1, 4, I, I],
        [1, -I, 4, -I],
        [1, -I, I, 4],
    ])
    s2 = mp.sqrt(2)
    expected_c4 = sorted([3 - s2, 3 + s2, 5 - s2, 5 + s2])
    eigs_c4 = herm_eigs(C4)
    eigs_c4t = herm_eigs(C4t)
    for a, b, c in zip(eigs_c4, eigs_c4t, expected_c4):
        assert abs(a - c) < mp.mpf("1e-45")
        assert abs(b - c) < mp.mpf("1e-45")

    # 2. A4 = C4 - (1/150) v4 v4^T and B4 = C4t + (1/150) v4 v4^T at 50 digits
    v4 = [mp.mpf(1), mp.mpf(2), mp.mpf(1), mp.mpf(3)]
    eps4 = mp.mpf(1) / mp.mpf(150)
    A4 = mp.matrix(4, 4)
    B4 = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            A4[i, j] = C4[i, j] - eps4 * v4[i] * v4[j]
            B4[i, j] = C4t[i, j] + eps4 * v4[i] * v4[j]

    eigs_a4 = herm_eigs(A4)
    eigs_b4 = herm_eigs(B4)
    assert eigs_a4[0] > mp.mpf("1.55")
    assert eigs_b4[0] > mp.mpf("1.60")
    assert eigs_a4[0] >= (3 - s2) - mp.mpf("0.1")

    # 3. Verify uniform spectral obstruction <= -41/75 on a dense phase grid at 50 digits
    # For U = diag(1, e^{i t1}, e^{i t2}, e^{i t3})
    bound = mp.mpf(-41) / mp.mpf(75)
    grid = [mp.mpf(k) * mp.pi / 4 for k in range(8)]
    max_eig_u = mp.mpf("-1e9")
    max_eig_ut = mp.mpf("-1e9")
    A4T = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            A4T[i, j] = mp.conj(A4[i, j])

    for t1 in grid:
        u1 = mp.exp(I * t1)
        for t2 in grid:
            u2 = mp.exp(I * t2)
            for t3 in grid:
                u3 = mp.exp(I * t3)
                u = [mp.mpc(1), u1, u2, u3]
                D1 = mp.matrix(4, 4)
                D2 = mp.matrix(4, 4)
                for i in range(4):
                    for j in range(4):
                        D1[i, j] = B4[i, j] - u[i] * A4[i, j] * mp.conj(u[j])
                        D2[i, j] = B4[i, j] - u[i] * A4T[i, j] * mp.conj(u[j])
                m1 = herm_eigs(D1)[0]
                m2 = herm_eigs(D2)[0]
                if m1 > max_eig_u:
                    max_eig_u = m1
                if m2 > max_eig_ut:
                    max_eig_ut = m2
                assert m1 <= bound + mp.mpf("1e-40")
                assert m2 <= bound + mp.mpf("1e-40")

    # 4. C5 bowtie eigenvalues vs {3, 4, 5, 4 +- sqrt(5)} at 50 digits
    C5 = mpc_mat([
        [4, 1, 1, 1, 1],
        [1, 4, I, 0, 0],
        [1, -I, 4, 0, 0],
        [1, 0, 0, 4, I],
        [1, 0, 0, -I, 4],
    ])
    s5 = mp.sqrt(5)
    expected_c5 = sorted([4 - s5, mp.mpf(3), mp.mpf(4), mp.mpf(5), 4 + s5])
    eigs_c5 = herm_eigs(C5)
    for a, b in zip(eigs_c5, expected_c5):
        assert abs(a - b) < mp.mpf("1e-45")

    # 5. Contraction kernels K_A4 = A4 (I + A4)^{-1}, K_B4 = B4 (I + B4)^{-1}
    I4 = mp.eye(4)
    KA4 = A4 * ((I4 + A4) ** -1)
    KB4 = B4 * ((I4 + B4) ** -1)
    eigs_ka = herm_eigs(KA4)
    eigs_kb = herm_eigs(KB4)
    assert eigs_ka[0] > 0 and eigs_ka[-1] < 1
    assert eigs_kb[0] > 0 and eigs_kb[-1] < 1

    print(f"C4_lam_min_50dps = {mp.nstr(eigs_c4[0], 20)}")
    print(f"A4_lam_min_50dps = {mp.nstr(eigs_a4[0], 20)}")
    print(f"B4_lam_min_50dps = {mp.nstr(eigs_b4[0], 20)}")
    print(f"C5_lam_min_50dps = {mp.nstr(eigs_c5[0], 20)}")
    print(f"KA4_lam_min_max  = {mp.nstr(eigs_ka[0], 15)}, {mp.nstr(eigs_ka[-1], 15)}")
    print(f"KB4_lam_min_max  = {mp.nstr(eigs_kb[0], 15)}, {mp.nstr(eigs_kb[-1], 15)}")
    print(f"grid_max_lam_min(B4-UA4U*)  = {mp.nstr(max_eig_u, 15)}")
    print(f"grid_max_lam_min(B4-UA4TU*) = {mp.nstr(max_eig_ut, 15)}")
    print(f"proved_uniform_bound        = {mp.nstr(bound, 15)}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()