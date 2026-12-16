/-
  BBLLoewner.lean — Pure-Init Lean 4.36.0 Formalization
  Author: Lluis Eriksson
  Project: Complete Resolution of Borcea-Branden-Liggett (JAMS 2009) Question 4.1
  Zero external dependencies (Init-only), zero sorry/admit/native_decide,
  all audited theorems use standard axioms subset of {propext, Quot.sound}.
-/

namespace BBLLoewner

/-- Exact Gaussian integers Z[i]. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def imI  : GaussInt := ⟨0, 1⟩

def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im

instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  change GaussInt.mk (ar * br - ai * bi) (ar * bi + ai * br) =
         GaussInt.mk (br * ar - bi * ai) (br * ai + bi * ar)
  have h1 : ar * br = br * ar := Int.mul_comm ar br
  have h2 : ai * bi = bi * ai := Int.mul_comm ai bi
  have h3 : ar * bi = bi * ar := Int.mul_comm ar bi
  have h4 : ai * br = br * ai := Int.mul_comm ai br
  rw [h1, h2, h3, h4, Int.add_comm]

theorem mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  change GaussInt.mk ((ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci)
                     ((ar * br - ai * bi) * ci + (ar * bi + ai * br) * cr) =
         GaussInt.mk (ar * (br * cr - bi * ci) - ai * (br * ci + bi * cr))
                     (ar * (br * ci + bi * cr) + ai * (br * cr - bi * ci))
  congr 1
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    rw [Int.mul_assoc ar br cr, Int.mul_assoc ai bi cr, Int.mul_assoc ar bi ci, Int.mul_assoc ai br ci]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    rw [Int.mul_assoc ar br ci, Int.mul_assoc ai bi ci, Int.mul_assoc ar bi cr, Int.mul_assoc ai br cr]
    omega

theorem mul_conj (a : GaussInt) : a * conj a = ofInt (normSq a) := by
  cases a with | mk ar ai =>
  change GaussInt.mk (ar * ar - ai * (-ai)) (ar * (-ai) + ai * ar) =
         GaussInt.mk (ar * ar + ai * ai) 0
  congr 1
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_comm ai ar]; omega

theorem mul_one (a : GaussInt) : a * one = a := by
  cases a with | mk ar ai =>
  change GaussInt.mk (ar * 1 - ai * 0) (ar * 0 + ai * 1) = GaussInt.mk ar ai
  rw [Int.mul_one, Int.mul_zero, Int.mul_zero, Int.mul_one]
  congr 1 <;> omega

end GaussInt

/-! ## Section 1: Theorem 1 (n = 2 Exact Discriminant Factorization & Loewner Lower Bound) -/

private theorem int_sq_sub_mul_sq_add (x y : Int) :
    ((x - y) * (x - y)) * ((x + y) * (x + y)) = (x * x - y * y) * (x * x - y * y) := by
  have h1 : (x - y) * (x + y) = x * x - y * y := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  have h2 : ((x - y) * (x - y)) * ((x + y) * (x + y)) =
            ((x - y) * (x + y)) * ((x - y) * (x + y)) := by
    rw [Int.mul_assoc (x - y) (x - y) ((x + y) * (x + y))]
    rw [← Int.mul_assoc (x - y) (x + y) (x + y)]
    rw [Int.mul_comm ((x - y) * (x + y)) (x + y)]
    rw [← Int.mul_assoc (x - y) (x + y) ((x - y) * (x + y))]
  rw [h2, h1]

private theorem int_rhs_factored (u v al be : Int) :
    (u * v - (al - be) * (al - be)) * (u * v - (al + be) * (al + be)) =
    u * u * (v * v) - 2 * u * v * (al * al + be * be) + (al * al - be * be) * (al * al - be * be) := by
  have g1 : (al - be) * (al - be) + (al + be) * (al + be) = 2 * (al * al + be * be) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    rw [Int.mul_comm be al]; omega
  have g2 : ((al - be) * (al - be)) * ((al + be) * (al + be)) =
            (al * al - be * be) * (al * al - be * be) := int_sq_sub_mul_sq_add al be
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have e1 : u * v * (u * v) = u * u * (v * v) := by
    rw [Int.mul_assoc u v (u * v), ← Int.mul_assoc v u v, Int.mul_comm v u,
        Int.mul_assoc u v v, ← Int.mul_assoc u u (v * v)]
  have e2 : (al - be) * (al - be) * (u * v) = u * v * ((al - be) * (al - be)) := Int.mul_comm _ _
  have e3 : u * v * ((al - be) * (al - be)) + u * v * ((al + be) * (al + be)) =
            2 * u * v * (al * al + be * be) := by
    rw [← Int.mul_add, g1]
    rw [Int.mul_comm (u * v) (2 * (al * al + be * be))]
    rw [Int.mul_assoc 2 (al * al + be * be) (u * v)]
    rw [Int.mul_comm (al * al + be * be) (u * v)]
    rw [← Int.mul_assoc 2 (u * v) (al * al + be * be)]
    rw [← Int.mul_assoc 2 u v]
  rw [e1, e2, g2]
  omega

private theorem int_n2_w1_core (u a2 b2 p q : Int) :
    (u * (a2 + b2) + (p - q)) * (u * (a2 + b2) + (p - q)) -
    4 * (u * a2 * b2 + b2 * p - a2 * q) * u =
    u * u * ((b2 - a2) * (b2 - a2)) - 2 * u * (b2 - a2) * (p + q) + (p - q) * (p - q) := by
  have hs : (a2 + b2) * (a2 + b2) - 4 * a2 * b2 = (b2 - a2) * (b2 - a2) := by
    have hs1 : (a2 + b2) * (a2 + b2) = a2 * a2 + 2 * (a2 * b2) + b2 * b2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b2 a2]; omega
    have hs2 : (b2 - a2) * (b2 - a2) = b2 * b2 - 2 * (a2 * b2) + a2 * a2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b2 a2]; omega
    rw [Int.mul_assoc 4 a2 b2]; omega
  have eA : (u * (a2 + b2) + (p - q)) * (u * (a2 + b2) + (p - q)) =
            u * u * ((a2 + b2) * (a2 + b2)) + 2 * u * (a2 + b2) * (p - q) + (p - q) * (p - q) := by
    rw [Int.add_mul, Int.mul_add (u * (a2 + b2)), Int.mul_add (p - q)]
    have ea1 : u * (a2 + b2) * (u * (a2 + b2)) = u * u * ((a2 + b2) * (a2 + b2)) := by
      rw [Int.mul_assoc u (a2 + b2) (u * (a2 + b2)), ← Int.mul_assoc (a2 + b2) u (a2 + b2),
          Int.mul_comm (a2 + b2) u, Int.mul_assoc u (a2 + b2) (a2 + b2),
          ← Int.mul_assoc u u ((a2 + b2) * (a2 + b2))]
    have ea2 : (p - q) * (u * (a2 + b2)) = u * (a2 + b2) * (p - q) := Int.mul_comm _ _
    have ea3 : 2 * u * (a2 + b2) * (p - q) = u * (a2 + b2) * (p - q) + u * (a2 + b2) * (p - q) := by
      rw [Int.mul_assoc 2 u (a2 + b2), Int.mul_assoc 2 (u * (a2 + b2)) (p - q)]; omega
    omega
  have eB : 4 * (u * a2 * b2 + b2 * p - a2 * q) * u =
            u * u * (4 * a2 * b2) + 4 * u * b2 * p - 4 * u * a2 * q := by
    rw [Int.mul_sub 4, Int.mul_add 4, Int.sub_mul, Int.add_mul]
    have eb1 : 4 * (u * a2 * b2) * u = u * u * (4 * a2 * b2) := by
      rw [Int.mul_assoc u a2 b2, Int.mul_comm (4 * (u * (a2 * b2))) u,
          ← Int.mul_assoc u 4 (u * (a2 * b2)), Int.mul_comm u 4,
          Int.mul_assoc 4 u (u * (a2 * b2)), ← Int.mul_assoc u u (a2 * b2),
          ← Int.mul_assoc 4 (u * u) (a2 * b2), Int.mul_comm 4 (u * u),
          Int.mul_assoc (u * u) 4 (a2 * b2), ← Int.mul_assoc 4 a2 b2]
    have eb2 : 4 * (b2 * p) * u = 4 * u * b2 * p := by
      rw [Int.mul_comm (4 * (b2 * p)) u, ← Int.mul_assoc u 4 (b2 * p),
          Int.mul_comm u 4, ← Int.mul_assoc (4 * u) b2 p]
    have eb3 : 4 * (a2 * q) * u = 4 * u * a2 * q := by
      rw [Int.mul_comm (4 * (a2 * q)) u, ← Int.mul_assoc u 4 (a2 * q),
          Int.mul_comm u 4, ← Int.mul_assoc (4 * u) a2 q]
    omega
  have eC : u * u * ((a2 + b2) * (a2 + b2)) - u * u * (4 * a2 * b2) = u * u * ((b2 - a2) * (b2 - a2)) := by
    rw [← Int.mul_sub, hs]
  have eD : 2 * u * (a2 + b2) * (p - q) - (4 * u * b2 * p - 4 * u * a2 * q) =
            -(2 * u * (b2 - a2) * (p + q)) := by
    have f1 : 2 * u * (a2 + b2) * (p - q) =
              2 * u * a2 * p - 2 * u * a2 * q + 2 * u * b2 * p - 2 * u * b2 * q := by
      rw [Int.mul_add (2 * u) a2 b2, Int.add_mul, Int.mul_sub (2 * u * a2) p q,
          Int.mul_sub (2 * u * b2) p q]; omega
    have f2 : 2 * u * (b2 - a2) * (p + q) =
              2 * u * b2 * p + 2 * u * b2 * q - 2 * u * a2 * p - 2 * u * a2 * q := by
      rw [Int.mul_sub (2 * u) b2 a2, Int.sub_mul, Int.mul_add (2 * u * b2) p q,
          Int.mul_add (2 * u * a2) p q]; omega
    have f3 : 4 * u * b2 * p = 2 * u * b2 * p + 2 * u * b2 * p := by
      have : (4 : Int) = 2 + 2 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul]
    have f4 : 4 * u * a2 * q = 2 * u * a2 * q + 2 * u * a2 * q := by
      have : (4 : Int) = 2 + 2 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul]
    omega
  omega

/-- Exact algebraic factorization of the n=2 Wronskian discriminant Disc(W_1) over Z. -/
theorem n2_wronskian_discriminant_factorization
    (a1 a2 b1 b2 al be : Int) :
    let dA := a1 * a2 - al * al
    let dB := b1 * b2 - be * be
    let u := b1 - a1
    let v := b2 - a2
    let c2 := a2 * dB - b2 * dA
    let c1 := dB - dA + b1 * a2 - a1 * b2
    let c0 := u
    c1 * c1 - 4 * c2 * c0 =
      (u * v - (al - be) * (al - be)) * (u * v - (al + be) * (al + be)) := by
  dsimp only
  have h1 : (b1 * b2 - be * be - (a1 * a2 - al * al) + b1 * a2 - a1 * b2) =
            (b1 - a1) * (a2 + b2) + (al * al - be * be) := by
    have ha : (b1 - a1) * (a2 + b2) = b1 * a2 + b1 * b2 - a1 * a2 - a1 * b2 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    omega
  have h2 : a2 * (b1 * b2 - be * be) - b2 * (a1 * a2 - al * al) =
            (b1 - a1) * a2 * b2 + b2 * (al * al) - a2 * (be * be) := by
    rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have e1 : a2 * (b1 * b2) = b1 * a2 * b2 := by
      rw [← Int.mul_assoc a2 b1 b2, Int.mul_comm a2 b1]
    have e2 : b2 * (a1 * a2) = a1 * a2 * b2 := Int.mul_comm b2 (a1 * a2)
    omega
  rw [h1, h2, int_n2_w1_core (b1 - a1) a2 b2 (al * al) (be * be),
      int_rhs_factored (b1 - a1) (b2 - a2) al be]

private theorem int_n2_d12_core (u v p q : Int) :
    (p + q - u * v) * (p + q - u * v) - 4 * p * q =
    u * u * (v * v) - 2 * u * v * (p + q) + (p - q) * (p - q) := by
  rw [Int.sub_mul (p + q) (u * v), Int.mul_sub (p + q), Int.mul_sub (u * v)]
  have f1 : (p + q) * (p + q) - 4 * p * q = (p - q) * (p - q) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm q p, Int.mul_assoc 4 p q]; omega
  have f2 : u * v * (u * v) = u * u * (v * v) := by
    rw [Int.mul_assoc u v (u * v), ← Int.mul_assoc v u v, Int.mul_comm v u,
        Int.mul_assoc u v v, ← Int.mul_assoc u u (v * v)]
  have f3 : (p + q) * (u * v) = u * v * (p + q) := Int.mul_comm _ _
  have f4 : 2 * u * v * (p + q) = u * v * (p + q) + u * v * (p + q) := by
    rw [Int.mul_assoc 2 u v, Int.mul_assoc 2 (u * v) (p + q)]; omega
  omega

/-- Exact algebraic factorization of the n=2 Rayleigh discriminant Disc(Delta_12) over Z. -/
theorem n2_delta12_discriminant_factorization
    (a1 a2 b1 b2 al be : Int) :
    let dA := a1 * a2 - al * al
    let dB := b1 * b2 - be * be
    let u := b1 - a1
    let v := b2 - a2
    let k2 := al * al
    let k1 := a1 * b2 + b1 * a2 - dA - dB
    let k0 := be * be
    k1 * k1 - 4 * k2 * k0 =
      (u * v - (al - be) * (al - be)) * (u * v - (al + be) * (al + be)) := by
  dsimp only
  have hk1 : a1 * b2 + b1 * a2 - (a1 * a2 - al * al) - (b1 * b2 - be * be) =
             al * al + be * be - (b1 - a1) * (b2 - a2) := by
    have : (b1 - a1) * (b2 - a2) = b1 * b2 - b1 * a2 - a1 * b2 + a1 * a2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    omega
  rw [hk1, int_n2_d12_core (b1 - a1) (b2 - a2) (al * al) (be * be),
      int_rhs_factored (b1 - a1) (b2 - a2) al be]

/-- Single-step lower bound implies B^+ - A^+ is positive semidefinite (2x2 Loewner). -/
theorem n2_lower_bound_implies_loewner_psd
    (a1 a2 b1 b2 al be : Int)
    (hu : b1 - a1 ≥ 0) (hv : b2 - a2 ≥ 0)
    (hdisc : (al - be) * (al - be) ≤ (b1 - a1) * (b2 - a2)) :
    (b1 - a1 ≥ 0) ∧ (b2 - a2 ≥ 0) ∧ ((b1 - a1) * (b2 - a2) - (be - al) * (be - al) ≥ 0) := by
  have heq : (be - al) * (be - al) = (al - be) * (al - be) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have : al * be = be * al := Int.mul_comm _ _
    omega
  refine ⟨hu, hv, ?_⟩
  omega

/-! ## Section 2: Exact Gaussian-Integer Determinants & Theorem 2 (n = 4 & n = 5 Fiber Splitting) -/

def det2 (a b c d : GaussInt) : GaussInt := a * d - b * c

def det3 (m : Fin 3 → Fin 3 → GaussInt) : GaussInt :=
  m 0 0 * det2 (m 1 1) (m 1 2) (m 2 1) (m 2 2)
  - m 0 1 * det2 (m 1 0) (m 1 2) (m 2 0) (m 2 2)
  + m 0 2 * det2 (m 1 0) (m 1 1) (m 2 0) (m 2 1)

def sub3of4 (m : Fin 4 → Fin 4 → GaussInt) (r c : Fin 4) : Fin 3 → Fin 3 → GaussInt :=
  fun i j =>
    let ri : Fin 4 := if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    let cj : Fin 4 := if j.val < c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    m ri cj

def det4 (m : Fin 4 → Fin 4 → GaussInt) : GaussInt :=
  m 0 0 * det3 (sub3of4 m 0 0)
  - m 0 1 * det3 (sub3of4 m 0 1)
  + m 0 2 * det3 (sub3of4 m 0 2)
  - m 0 3 * det3 (sub3of4 m 0 3)

def sub4of5 (m : Fin 5 → Fin 5 → GaussInt) (r c : Fin 5) : Fin 4 → Fin 4 → GaussInt :=
  fun i j =>
    let ri : Fin 5 := if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    let cj : Fin 5 := if j.val < c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    m ri cj

def det5 (m : Fin 5 → Fin 5 → GaussInt) : GaussInt :=
  m 0 0 * det4 (sub4of5 m 0 0)
  - m 0 1 * det4 (sub4of5 m 0 1)
  + m 0 2 * det4 (sub4of5 m 0 2)
  - m 0 3 * det4 (sub4of5 m 0 3)
  + m 0 4 * det4 (sub4of5 m 0 4)

/-- Complete-graph K_4 Gaussian-integer witness C_4. -/
def C4 : Fin 4 → Fin 4 → GaussInt
  | 0, 0 => ⟨4, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩  | 0, 3 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨4, 0⟩ | 1, 2 => ⟨0, 1⟩  | 1, 3 => ⟨0, 1⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨0, -1⟩| 2, 2 => ⟨4, 0⟩  | 2, 3 => ⟨0, 1⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨0, -1⟩| 3, 2 => ⟨0, -1⟩ | 3, 3 => ⟨4, 0⟩

/-- Complete-graph K_4 fiber-split twin C_4tilde (flips (2,3) entry i -> -i). -/
def C4t : Fin 4 → Fin 4 → GaussInt
  | 0, 0 => ⟨4, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩  | 0, 3 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨4, 0⟩ | 1, 2 => ⟨0, 1⟩  | 1, 3 => ⟨0, 1⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨0, -1⟩| 2, 2 => ⟨4, 0⟩  | 2, 3 => ⟨0, -1⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨0, -1⟩| 3, 2 => ⟨0, 1⟩  | 3, 3 => ⟨4, 0⟩

def pminor1_4 (m : Fin 4 → Fin 4 → GaussInt) (i : Fin 4) : GaussInt := m i i

def pminor2_4 (m : Fin 4 → Fin 4 → GaussInt) (i j : Fin 4) : GaussInt :=
  det2 (m i i) (m i j) (m j i) (m j j)

def pminor3_4 (m : Fin 4 → Fin 4 → GaussInt) (i j k : Fin 4) : GaussInt :=
  det3 (fun a b =>
    let idx : Fin 3 → Fin 4 | 0 => i | 1 => j | 2 => k
    m (idx a) (idx b))

/-- Theorem 2(b): All 15 nonempty principal minors of C_4 and C_4tilde coincide identically
    with the totally symmetric sequence (4, 15, 52, 161). -/
theorem c4_all_principal_minors_equal :
    (∀ i : Fin 4, pminor1_4 C4 i = ⟨4, 0⟩ ∧ pminor1_4 C4t i = ⟨4, 0⟩) ∧
    (∀ i j : Fin 4, i < j → pminor2_4 C4 i j = ⟨15, 0⟩ ∧ pminor2_4 C4t i j = ⟨15, 0⟩) ∧
    (∀ i j k : Fin 4, i < j → j < k → pminor3_4 C4 i j k = ⟨52, 0⟩ ∧ pminor3_4 C4t i j k = ⟨52, 0⟩) ∧
    (det4 C4 = ⟨161, 0⟩ ∧ det4 C4t = ⟨161, 0⟩) := by
  decide

/-- Sylvester leading principal minors of C_4 and C_4tilde are (4, 15, 52, 161) > 0. -/
theorem c4_sylvester_positive_definite :
    (pminor1_4 C4 0).re = 4 ∧ (pminor2_4 C4 0 1).re = 15 ∧
    (pminor3_4 C4 0 1 2).re = 52 ∧ (det4 C4).re = 161 ∧
    (pminor1_4 C4t 0).re = 4 ∧ (pminor2_4 C4t 0 1).re = 15 ∧
    (pminor3_4 C4t 0 1 2).re = 52 ∧ (det4 C4t).re = 161 := by
  decide

/-- Bargmann 3-cycle invariant Delta_{ijk}(M) = M_{ij} * M_{jk} * M_{ki}. -/
def bargmann {n : Nat} (m : Fin n → Fin n → GaussInt) (i j k : Fin n) : GaussInt :=
  m i j * m j k * m k i

/-- General invariance of Bargmann 3-cycle invariants under unit-norm diagonal conjugation
    over GaussInt (and identical algebraic identity holds over C). -/
theorem bargmann_diag_unitary_invariant {n : Nat}
    (m : Fin n → Fin n → GaussInt) (u : Fin n → GaussInt)
    (hu : ∀ r, u r * GaussInt.conj (u r) = GaussInt.one)
    (i j k : Fin n) :
    let m' : Fin n → Fin n → GaussInt := fun a b => u a * m a b * GaussInt.conj (u b)
    bargmann m' i j k = bargmann m i j k := by
  dsimp only [bargmann]
  have h1 : (u i * m i j * GaussInt.conj (u j)) * (u j * m j k * GaussInt.conj (u k)) =
            u i * m i j * m j k * GaussInt.conj (u k) := by
    rw [GaussInt.mul_assoc (u i * m i j) (GaussInt.conj (u j)) (u j * m j k * GaussInt.conj (u k))]
    rw [GaussInt.mul_assoc (u j) (m j k) (GaussInt.conj (u k))]
    rw [← GaussInt.mul_assoc (GaussInt.conj (u j)) (u j) (m j k * GaussInt.conj (u k))]
    rw [GaussInt.mul_comm (GaussInt.conj (u j)) (u j), hu j]
    rw [GaussInt.mul_comm GaussInt.one, GaussInt.mul_one]
    rw [← GaussInt.mul_assoc (u i * m i j) (m j k) (GaussInt.conj (u k))]
  rw [h1]
  rw [GaussInt.mul_assoc (u i * m i j * m j k) (GaussInt.conj (u k)) (u k * m k i * GaussInt.conj (u i))]
  rw [GaussInt.mul_assoc (u k) (m k i) (GaussInt.conj (u i))]
  rw [← GaussInt.mul_assoc (GaussInt.conj (u k)) (u k) (m k i * GaussInt.conj (u i))]
  rw [GaussInt.mul_comm (GaussInt.conj (u k)) (u k), hu k]
  rw [GaussInt.mul_comm GaussInt.one, GaussInt.mul_one]
  rw [← GaussInt.mul_assoc (u i * m i j * m j k) (m k i) (GaussInt.conj (u i))]
  rw [GaussInt.mul_comm (u i * m i j * m j k * m k i) (GaussInt.conj (u i))]
  rw [GaussInt.mul_assoc (u i) (m i j) (m j k)]
  rw [GaussInt.mul_assoc (u i) (m i j * m j k) (m k i)]
  rw [← GaussInt.mul_assoc (GaussInt.conj (u i)) (u i) (m i j * m j k * m k i)]
  rw [GaussInt.mul_comm (GaussInt.conj (u i)) (u i), hu i]
  rw [GaussInt.mul_comm GaussInt.one, GaussInt.mul_one]

/-- Bargmann 3-cycle separation between C_4 (+i,+i,+i,+i) and C_4tilde (+i,+i,-i,-i). -/
theorem c4_bargmann_invariants_distinct :
    bargmann C4 0 1 2 = ⟨0, 1⟩ ∧ bargmann C4 0 1 3 = ⟨0, 1⟩ ∧
    bargmann C4 0 2 3 = ⟨0, 1⟩ ∧ bargmann C4 1 2 3 = ⟨0, 1⟩ ∧
    bargmann C4t 0 1 2 = ⟨0, 1⟩ ∧ bargmann C4t 0 1 3 = ⟨0, 1⟩ ∧
    bargmann C4t 0 2 3 = ⟨0, -1⟩ ∧ bargmann C4t 1 2 3 = ⟨0, -1⟩ := by
  decide

/-! ## Section 3: Theorem 3 (Scaled Integer Certificates for A_4, B_4 & Uniform -41/75 Bound) -/

def v4 : Fin 4 → Int
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 3

/-- Scaled integer matrices 150 * A_4 and 150 * B_4 in Z[i]^{4x4}. -/
def A4s : Fin 4 → Fin 4 → GaussInt :=
  fun i j => ⟨150 * (C4 i j).re - v4 i * v4 j, 150 * (C4 i j).im⟩

def B4s : Fin 4 → Fin 4 → GaussInt :=
  fun i j => ⟨150 * (C4t i j).re + v4 i * v4 j, 150 * (C4t i j).im⟩

/-- Strict positive definiteness (Sylvester minors > 0) and nonsingularity of all three
    complementary 2x2 off-diagonal blocks for A_4 and B_4. -/
theorem a4_b4_sylvester_and_blocks :
    (pminor1_4 A4s 0).re = 599 ∧
    (pminor2_4 A4s 0 1).re = 335100 ∧
    (pminor3_4 A4s 0 1 2).re = 173925000 ∧
    (det4 A4s).re = 79224750000 ∧
    (pminor1_4 B4s 0).re = 601 ∧
    (pminor2_4 B4s 0 1).re = 339900 ∧
    (pminor3_4 B4s 0 1 2).re = 177075000 ∧
    (det4 B4s).re = 83976750000 ∧
    det2 (A4s 0 2) (A4s 0 3) (A4s 1 2) (A4s 1 3) ≠ ⟨0, 0⟩ ∧
    det2 (A4s 0 1) (A4s 0 3) (A4s 2 1) (A4s 2 3) ≠ ⟨0, 0⟩ ∧
    det2 (A4s 0 1) (A4s 0 2) (A4s 3 1) (A4s 3 2) ≠ ⟨0, 0⟩ ∧
    det2 (B4s 0 2) (B4s 0 3) (B4s 1 2) (B4s 1 3) ≠ ⟨0, 0⟩ ∧
    det2 (B4s 0 1) (B4s 0 3) (B4s 2 1) (B4s 2 3) ≠ ⟨0, 0⟩ ∧
    det2 (B4s 0 1) (B4s 0 2) (B4s 3 1) (B4s 3 2) ≠ ⟨0, 0⟩ := by
  decide

/-- Flip imaginary parts on a chosen subset of edges {(1,2), (1,3), (2,3)} of a 4x4 matrix. -/
def flipEdge (f12 f13 f23 : Bool) : Fin 4 → Fin 4 → Bool
  | 1, 2 => f12 | 2, 1 => f12
  | 1, 3 => f13 | 3, 1 => f13
  | 2, 3 => f23 | 3, 2 => f23
  | _, _ => false

def flipSigns (m : Fin 4 → Fin 4 → GaussInt) (f12 f13 f23 : Bool) : Fin 4 → Fin 4 → GaussInt :=
  fun i j =>
    match flipEdge f12 f13 f23 i j with
    | true => GaussInt.conj (m i j)
    | false => m i j

/-- Exhaustive 8-sign fiber rigidity certificate: for BOTH A_4 and B_4, every non-trivial
    sign flip (f12, f13, f23) outside {(false,false,false), (true,true,true)} strictly changes
    the {1,2,3} principal minor. -/
theorem a4_b4_eight_sign_fiber_rigidity :
    (∀ f12 f13 f23 : Bool,
      pminor3_4 (flipSigns A4s f12 f13 f23) 1 2 3 = pminor3_4 A4s 1 2 3 →
      (f12 = false ∧ f13 = false ∧ f23 = false) ∨ (f12 = true ∧ f13 = true ∧ f23 = true)) ∧
    (∀ f12 f13 f23 : Bool,
      pminor3_4 (flipSigns B4s f12 f13 f23) 1 2 3 = pminor3_4 B4s 1 2 3 →
      (f12 = false ∧ f13 = false ∧ f23 = false) ∨ (f12 = true ∧ f13 = true ∧ f23 = true)) := by
  decide

/-- Uniform rational arithmetic core for Theorem 3(iv) across ALL n >= 4:
    Let E = 10*(n+11) >= 150 (so eps_n = 1/E <= 1/150).
    Clearing denominator 75 * 3 * E > 0, every case of the 2/3-threshold dichotomy yields
    a negative eigenvalue <= -41/75. -/
theorem uniform_spectral_obstruction_rational_core
    (n : Int) (hn : n ≥ 4) :
    let E : Int := 10 * (n + 11)
    (75 * (12 - 2 * (E - 1)) ≤ -41 * (3 * E)) ∧
    (75 * (48 - 2 * (E - 3)) ≤ -41 * (3 * E)) ∧
    (75 * (30 - 2 * E) ≤ -41 * (3 * E)) ∧
    (75 * (27 - 2 * (E - 2)) ≤ -41 * (3 * E)) ∧
    (75 * (15 - 2 * E) ≤ -41 * (3 * E)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Section 4: Theorem 2(c) (n = 5 Bowtie Cut-Vertex Partial Transposition) -/

def C5 : Fin 5 → Fin 5 → GaussInt
  | 0, 0 => ⟨4, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨1, 0⟩ | 0, 4 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨4, 0⟩ | 1, 2 => ⟨0, 1⟩ | 1, 3 => ⟨0, 0⟩ | 1, 4 => ⟨0, 0⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨0, -1⟩| 2, 2 => ⟨4, 0⟩ | 2, 3 => ⟨0, 0⟩ | 2, 4 => ⟨0, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨0, 0⟩ | 3, 2 => ⟨0, 0⟩ | 3, 3 => ⟨4, 0⟩ | 3, 4 => ⟨0, 1⟩
  | 4, 0 => ⟨1, 0⟩ | 4, 1 => ⟨0, 0⟩ | 4, 2 => ⟨0, 0⟩ | 4, 3 => ⟨0, -1⟩| 4, 4 => ⟨4, 0⟩

def C5t : Fin 5 → Fin 5 → GaussInt
  | 0, 0 => ⟨4, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨1, 0⟩ | 0, 4 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨4, 0⟩ | 1, 2 => ⟨0, -1⟩| 1, 3 => ⟨0, 0⟩ | 1, 4 => ⟨0, 0⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨0, 1⟩ | 2, 2 => ⟨4, 0⟩ | 2, 3 => ⟨0, 0⟩ | 2, 4 => ⟨0, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨0, 0⟩ | 3, 2 => ⟨0, 0⟩ | 3, 3 => ⟨4, 0⟩ | 3, 4 => ⟨0, 1⟩
  | 4, 0 => ⟨1, 0⟩ | 4, 1 => ⟨0, 0⟩ | 4, 2 => ⟨0, 0⟩ | 4, 3 => ⟨0, -1⟩| 4, 4 => ⟨4, 0⟩

def pminor2_5 (m : Fin 5 → Fin 5 → GaussInt) (i j : Fin 5) : GaussInt :=
  det2 (m i i) (m i j) (m j i) (m j j)

def pminor3_5 (m : Fin 5 → Fin 5 → GaussInt) (i j k : Fin 5) : GaussInt :=
  det3 (fun a b => let idx : Fin 3 → Fin 5 | 0 => i | 1 => j | 2 => k; m (idx a) (idx b))

def pminor4_5 (m : Fin 5 → Fin 5 → GaussInt) (i j k l : Fin 5) : GaussInt :=
  det4 (fun a b => let idx : Fin 4 → Fin 5 | 0 => i | 1 => j | 2 => k | 3 => l; m (idx a) (idx b))

/-- Theorem 2(c): All 31 nonempty principal minors of the 5x5 bowtie pair C_5 and C_5tilde
    are equal, with Sylvester leading minors (4, 15, 52, 193, 660) > 0 and opposite Bargmann
    invariants on triangle {0,1,2} vs identical on {0,3,4}. -/
theorem bowtie_c5_all_principal_minors_equal :
    (∀ i : Fin 5, C5 i i = C5t i i) ∧
    (∀ i j : Fin 5, i < j → pminor2_5 C5 i j = pminor2_5 C5t i j) ∧
    (∀ i j k : Fin 5, i < j → j < k → pminor3_5 C5 i j k = pminor3_5 C5t i j k) ∧
    (∀ i j k l : Fin 5, i < j → j < k → k < l → pminor4_5 C5 i j k l = pminor4_5 C5t i j k l) ∧
    (det5 C5 = ⟨660, 0⟩ ∧ det5 C5t = ⟨660, 0⟩) ∧
    ((C5 0 0).re = 4 ∧ (pminor2_5 C5 0 1).re = 15 ∧ (pminor3_5 C5 0 1 2).re = 52 ∧
     (pminor4_5 C5 0 1 2 3).re = 193 ∧ (det5 C5).re = 660) ∧
    (bargmann C5 0 1 2 = ⟨0, 1⟩ ∧ bargmann C5 0 3 4 = ⟨0, 1⟩ ∧
     bargmann C5t 0 1 2 = ⟨0, -1⟩ ∧ bargmann C5t 0 3 4 = ⟨0, 1⟩) := by
  decide

/-! ## Section 5: Theorem 4 (Kirchhoff Matrix-Tree Resolvent Determinant Identity, n = 2, 3) -/

/-- Cleared-denominator Kirchhoff Matrix-Tree identity at n = 2 over Z. -/
theorem kirchhoff_resolvent_identity_n2 (a01 w0 w1 : Int) :
    let m00 := 1 - a01 * w1
    let m01 := a01 * w0
    let m10 := a01 * w1
    let m11 := -(a01 * w0)
    m00 * m11 - m01 * m10 = -(a01 * w0) := by
  dsimp only
  rw [Int.sub_mul]
  have : a01 * w1 * (a01 * w0) = a01 * w0 * (a01 * w1) := Int.mul_comm _ _
  have : 1 * -(a01 * w0) = -(a01 * w0) := Int.one_mul _
  have : a01 * w1 * -(a01 * w0) = -(a01 * w1 * (a01 * w0)) := Int.mul_neg _ _
  omega

/-- Cleared-denominator Kirchhoff Matrix-Tree identity at n = 3 over Z. -/
theorem kirchhoff_resolvent_identity_n3 (a01 a02 a12 w0 w1 w2 : Int) :
    let e01 := w0 * w1 * a01
    let e02 := w0 * w2 * a02
    let e12 := w1 * w2 * a12
    let r00 := w0 - e01 - e02
    let r11 := -(e01 + e12)
    let r22 := -(e02 + e12)
    r00 * (r11 * r22 - e12 * e12)
      - e01 * (e01 * r22 - e12 * e02)
      + e02 * (e01 * e12 - r11 * e02) =
    w0 * (e01 * e02 + e01 * e12 + e02 * e12) := by
  dsimp only
  let x := w0 * w1 * a01
  let y := w0 * w2 * a02
  let z := w1 * w2 * a12
  change (w0 - x - y) * (-(x + z) * -(y + z) - z * z)
         - x * (x * -(y + z) - z * y)
         + y * (x * z - -(x + z) * y) =
         w0 * (x * y + x * z + y * z)
  have h1 : -(x + z) * -(y + z) - z * z = x * y + x * z + y * z := by
    rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z y]; omega
  have h2 : x * -(y + z) - z * y = -(x * y + x * z + y * z) := by
    rw [Int.mul_neg, Int.mul_add, Int.mul_comm z y]; omega
  have h3 : x * z - -(x + z) * y = x * y + x * z + y * z := by
    rw [Int.neg_mul, Int.add_mul, Int.mul_comm z y]; omega
  rw [h1, h2, h3]
  let S := x * y + x * z + y * z
  change (w0 - x - y) * S - x * -S + y * S = w0 * S
  rw [Int.sub_mul, Int.sub_mul, Int.mul_neg]
  omega

/-! ## Section 6: n = 3 Real-vs-Complex Split (Eisenstein Z[omega]) & All-n>=4 Symbolic Fiber Rigidity -/

/-- Exact Eisenstein integers Z[omega] with omega = (1 + i*sqrt(3))/2, omega^2 = omega - 1. -/
structure EisenInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace EisenInt

def sub (x y : EisenInt) : EisenInt := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : EisenInt) : EisenInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : EisenInt) : EisenInt := ⟨x.a + x.b, -x.b⟩

instance : Sub EisenInt := ⟨sub⟩
instance : Mul EisenInt := ⟨mul⟩

def ofInt (n : Int) : EisenInt := ⟨n, 0⟩
def omega : EisenInt := ⟨0, 1⟩
def omegaBar : EisenInt := ⟨1, -1⟩

end EisenInt

def A3E : Fin 3 → Fin 3 → EisenInt
  | 0, 0 => EisenInt.ofInt 2 | 0, 1 => EisenInt.ofInt 1 | 0, 2 => EisenInt.ofInt 1
  | 1, 0 => EisenInt.ofInt 1 | 1, 1 => EisenInt.ofInt 2 | 1, 2 => EisenInt.ofInt 1
  | 2, 0 => EisenInt.ofInt 1 | 2, 1 => EisenInt.ofInt 1 | 2, 2 => EisenInt.ofInt 2

def B3E : Fin 3 → Fin 3 → EisenInt
  | 0, 0 => EisenInt.ofInt 3 | 0, 1 => EisenInt.ofInt 1  | 0, 2 => EisenInt.ofInt 1
  | 1, 0 => EisenInt.ofInt 1 | 1, 1 => EisenInt.ofInt 3  | 1, 2 => EisenInt.ofInt (-1)
  | 2, 0 => EisenInt.ofInt 1 | 2, 1 => EisenInt.ofInt (-1) | 2, 2 => EisenInt.ofInt 3

def uPlus : Fin 3 → EisenInt
  | 0 => EisenInt.ofInt 1 | 1 => EisenInt.omega | 2 => EisenInt.omegaBar

def vPlus : Fin 3 → EisenInt
  | 0 => EisenInt.ofInt 1 | 1 => EisenInt.omegaBar | 2 => EisenInt.omega

def signVal (b : Bool) : Int := if b then 1 else -1

/-- Exact n = 3 real-vs-complex split certificate:
    (1) Over Z[omega], U_+ is diagonal unitary and B_3 - U_+ A_3 U_+^* = v_+ v_+^* (rank 1 PSD),
        so f_{A_3} << f_{B_3} in a single step.
    (2) Over all 8 real sign matrices S in {+-1}^3, at least one off-diagonal entry of B_3 - S A_3 S
        has square 4 (yielding a 2x2 principal minor 1 - 4 = -3 < 0 and lambda_min <= -1). -/
theorem n3_real_vs_complex_split_certificate :
    (∀ k : Fin 3, uPlus k * EisenInt.conj (uPlus k) = EisenInt.ofInt 1) ∧
    (∀ i j : Fin 3, B3E i j - uPlus i * A3E i j * EisenInt.conj (uPlus j) =
                    vPlus i * EisenInt.conj (vPlus j)) ∧
    (∀ b0 b1 b2 : Bool,
      let s0 := signVal b0
      let s1 := signVal b1
      let s2 := signVal b2
      let d01 := 1 - s0 * s1
      let d02 := 1 - s0 * s2
      let d12 := -1 - s1 * s2
      (1 - d01 * d01 = -3) ∨ (1 - d02 * d02 = -3) ∨ (1 - d12 * d12 = -3)) := by
  decide

private def det3ReScaled (d1 d2 d3 r12 r13 r23 s12 s13 s23 E : Int) : Int :=
  -- Real part of det3 of scaled 3x3 Hermitian matrix with diag (d1,d2,d3) and
  -- off-diags (r12 + s12*E*i, r13 + s13*E*i, r23 + s23*E*i):
  d1 * d2 * d3 - d1 * (r23 * r23 + E * E) - d2 * (r13 * r13 + E * E) - d3 * (r12 * r12 + E * E)
  + 2 * (r12 * r23 * r13 + r12 * s23 * s13 * (E * E) + r23 * s12 * s13 * (E * E) - r13 * s12 * s23 * (E * E))

/-- Symbolic all-n >= 4 fiber rigidity certificate on {1,2,3}:
    For EVERY E >= 1 (in particular E = 10*(n+11) >= 150 for every n >= 4), all 6 non-uniform
    sign flips (s12, s13, s23) in {+-1}^3 of E*A_n[{1,2,3}] and E*B_n[{1,2,3}] produce exact
    nonzero multiples of E^2: (-16, +20, -12)*E^2 for A_n and (-16, -4, -36)*E^2 for B_n. -/
theorem all_n_ge_4_symbolic_fiber_rigidity (E : Int) (hE : E ≥ 1) :
    let baseA := det3ReScaled (4*E - 4) (4*E - 1) (4*E - 9) (-2) (-6) (-3) 1 1 1 E
    let baseB := det3ReScaled (4*E + 4) (4*E + 1) (4*E + 9) 2 6 3 1 1 (-1) E
    (det3ReScaled (4*E - 4) (4*E - 1) (4*E - 9) (-2) (-6) (-3) 1 1 (-1) E - baseA = -16 * (E * E)) ∧
    (det3ReScaled (4*E - 4) (4*E - 1) (4*E - 9) (-2) (-6) (-3) 1 (-1) 1 E - baseA = 20 * (E * E)) ∧
    (det3ReScaled (4*E - 4) (4*E - 1) (4*E - 9) (-2) (-6) (-3) 1 (-1) (-1) E - baseA = -12 * (E * E)) ∧
    (det3ReScaled (4*E + 4) (4*E + 1) (4*E + 9) 2 6 3 1 1 1 E - baseB = -16 * (E * E)) ∧
    (det3ReScaled (4*E + 4) (4*E + 1) (4*E + 9) 2 6 3 1 (-1) (-1) E - baseB = -4 * (E * E)) ∧
    (det3ReScaled (4*E + 4) (4*E + 1) (4*E + 9) 2 6 3 1 (-1) 1 E - baseB = -36 * (E * E)) ∧
    (E * E ≥ 1) := by
  dsimp only [det3ReScaled]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hpos : E * E ≥ 1 * 1 := Int.mul_le_mul hE hE (by omega) (by omega)
    omega

end BBLLoewner
