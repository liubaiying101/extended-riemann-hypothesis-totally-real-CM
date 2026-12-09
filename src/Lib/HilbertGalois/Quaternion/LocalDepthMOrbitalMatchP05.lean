module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Lib.HilbertModularForms.Analytic.Forms

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section GL2DepthMTestFn
section QuadPairInst

instance instCommRingQuadPair {k : Type*} [CommRing k] (t d : k) :
    CommRing (QuadPair t d) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  mul := qpMul t d
  nsmul n a := ⟨n * a.fst, n * a.snd⟩
  zsmul z a := ⟨z * a.fst, z * a.snd⟩
  npow := qpPow t d
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  nsmul_zero a := by ext <;> change ((0 : ℕ) : k) * _ = 0 <;> simp
  nsmul_succ n a := by
    ext <;> change ((n + 1 : ℕ) : k) * _ = ((n : ℕ) : k) * _ + _ <;> push_cast <;> ring
  zsmul_zero' a := by ext <;> change ((0 : ℤ) : k) * _ = 0 <;> simp
  zsmul_succ' n a := by
    ext <;> change (((n.succ : ℕ) : ℤ) : k) * _ = (((n : ℕ) : ℤ) : k) * _ + _ <;> push_cast <;> ring
  zsmul_neg' n a := by
    ext
    · change ((Int.negSucc n : ℤ) : k) * a.fst = -((((n.succ : ℕ) : ℤ) : k) * a.fst)
      rw [Int.cast_negSucc]; push_cast; ring
    · change ((Int.negSucc n : ℤ) : k) * a.snd = -((((n.succ : ℕ) : ℤ) : k) * a.snd)
      rw [Int.cast_negSucc]; push_cast; ring
  npow_zero a := rfl
  npow_succ n a := rfl
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by
    ext
    · change a.fst * (b.fst + c.fst) - d * a.snd * (b.snd + c.snd) =
        (a.fst * b.fst - d * a.snd * b.snd) + (a.fst * c.fst - d * a.snd * c.snd); ring
    · change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) + t * a.snd * (b.snd + c.snd) =
        (a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd) +
          (a.fst * c.snd + a.snd * c.fst + t * a.snd * c.snd); ring
  right_distrib a b c := by
    ext
    · change (a.fst + b.fst) * c.fst - d * (a.snd + b.snd) * c.snd =
        (a.fst * c.fst - d * a.snd * c.snd) + (b.fst * c.fst - d * b.snd * c.snd); ring
    · change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst + t * (a.snd + b.snd) * c.snd =
        (a.fst * c.snd + a.snd * c.fst + t * a.snd * c.snd) +
          (b.fst * c.snd + b.snd * c.fst + t * b.snd * c.snd); ring
  zero_mul a := by
    ext
    · change (0 : k) * a.fst - d * 0 * a.snd = 0; ring
    · change (0 : k) * a.snd + 0 * a.fst + t * 0 * a.snd = 0; ring
  mul_zero a := by
    ext
    · change a.fst * 0 - d * a.snd * 0 = 0; ring
    · change a.fst * 0 + a.snd * 0 + t * a.snd * 0 = 0; ring
  mul_assoc a b c := by
    ext
    · change (a.fst * b.fst - d * a.snd * b.snd) * c.fst -
          d * (a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd) * c.snd =
        a.fst * (b.fst * c.fst - d * b.snd * c.snd) -
          d * a.snd * (b.fst * c.snd + b.snd * c.fst + t * b.snd * c.snd); ring
    · change (a.fst * b.fst - d * a.snd * b.snd) * c.snd +
          (a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd) * c.fst +
          t * (a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd) * c.snd =
        a.fst * (b.fst * c.snd + b.snd * c.fst + t * b.snd * c.snd) +
          a.snd * (b.fst * c.fst - d * b.snd * c.snd) +
          t * a.snd * (b.fst * c.snd + b.snd * c.fst + t * b.snd * c.snd); ring
  one_mul a := by
    ext
    · change (1 : k) * a.fst - d * 0 * a.snd = a.fst; ring
    · change (1 : k) * a.snd + 0 * a.fst + t * 0 * a.snd = a.snd; ring
  mul_one a := by
    ext
    · change a.fst * 1 - d * a.snd * 0 = a.fst; ring
    · change a.fst * 0 + a.snd * 1 + t * a.snd * 0 = a.snd; ring
  mul_comm a b := by
    ext
    · change a.fst * b.fst - d * a.snd * b.snd = b.fst * a.fst - d * b.snd * a.snd; ring
    · change a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd =
        b.fst * a.snd + b.snd * a.fst + t * b.snd * a.snd; ring
  natCast_zero := by ext; exact Nat.cast_zero; rfl
  natCast_succ n := by ext <;> [exact Nat.cast_succ n; exact (add_zero 0).symm]
  intCast_ofNat n := by ext; exact Int.cast_natCast n; rfl
  intCast_negSucc n := by
    ext
    · change (Int.negSucc n : k) = -((n + 1 : ℕ) : k); rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    · change (0 : k) = -0; simp

@[simp] lemma qp_zero_f {k : Type*} [CommRing k] (t d : k) : (0 : QuadPair t d).fst = 0 := rfl
@[simp] lemma qp_zero_s {k : Type*} [CommRing k] (t d : k) : (0 : QuadPair t d).snd = 0 := rfl
@[simp] lemma qp_one_f {k : Type*} [CommRing k] (t d : k) : (1 : QuadPair t d).fst = 1 := rfl
@[simp] lemma qp_one_s {k : Type*} [CommRing k] (t d : k) : (1 : QuadPair t d).snd = 0 := rfl
@[simp] lemma qp_add_f {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) :
    (a + b).fst = a.fst + b.fst := rfl
@[simp] lemma qp_add_s {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) :
    (a + b).snd = a.snd + b.snd := rfl
@[simp] lemma qp_neg_f {k : Type*} [CommRing k] (t d : k) (a : QuadPair t d) :
    (-a).fst = -a.fst := rfl
@[simp] lemma qp_neg_s {k : Type*} [CommRing k] (t d : k) (a : QuadPair t d) :
    (-a).snd = -a.snd := rfl
@[simp] lemma qp_sub_f {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) :
    (a - b).fst = a.fst - b.fst := rfl
@[simp] lemma qp_sub_s {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) :
    (a - b).snd = a.snd - b.snd := rfl
@[simp] lemma qp_mul_f {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) :
    (a * b).fst = a.fst * b.fst - d * a.snd * b.snd := rfl
@[simp] lemma qp_mul_s {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) :
    (a * b).snd = a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd := rfl

@[instance_reducible]
def quadPairField {k : Type*} [Field k] (t d : k)
    (hirr : ∀ x : k, x ^ 2 - t * x + d ≠ 0) : Field (QuadPair t d) :=
  { instCommRingQuadPair t d with
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ zero_ne_one (congrArg QuadPair.fst h)⟩
    inv a :=
      let N := quadNorm t d a.fst a.snd
      ⟨(a.fst + t * a.snd) / N, -a.snd / N⟩
    mul_inv_cancel a ha := by
      have hne : ¬ (a.fst = 0 ∧ a.snd = 0) := fun ⟨h1, h2⟩ ↦ ha (by ext <;> assumption)
      have hN : quadNorm t d a.fst a.snd ≠ 0 := quadNorm_ne_zero hirr hne
      ext
      · change a.fst * ((a.fst + t * a.snd) / quadNorm t d a.fst a.snd) -
            d * a.snd * (-a.snd / quadNorm t d a.fst a.snd) = 1
        calc a.fst * ((a.fst + t * a.snd) / quadNorm t d a.fst a.snd) -
              d * a.snd * (-a.snd / quadNorm t d a.fst a.snd)
            = (a.fst * (a.fst + t * a.snd) + d * a.snd ^ 2) / quadNorm t d a.fst a.snd := by ring
          _ = quadNorm t d a.fst a.snd / quadNorm t d a.fst a.snd := by dsimp [quadNorm]; ring
          _ = 1 := div_self hN
      · change a.fst * (-a.snd / quadNorm t d a.fst a.snd) +
            a.snd * ((a.fst + t * a.snd) / quadNorm t d a.fst a.snd) +
            t * a.snd * (-a.snd / quadNorm t d a.fst a.snd) = 0
        calc a.fst * (-a.snd / quadNorm t d a.fst a.snd) +
              a.snd * ((a.fst + t * a.snd) / quadNorm t d a.fst a.snd) +
              t * a.snd * (-a.snd / quadNorm t d a.fst a.snd)
            = 0 / quadNorm t d a.fst a.snd := by ring
          _ = 0 := zero_div _
    inv_zero := by ext <;> simp [quadNorm]
    ratCast q := ⟨(q : k), 0⟩
    nnratCast q := ⟨(q : k), 0⟩
    ratCast_def q := by
      have hdiv (x y : k) : x / y =
          x * ((y + t * 0) / quadNorm t d y 0) - d * 0 * (-0 / quadNorm t d y 0) := by
        rcases eq_or_ne y 0 with rfl | hy
        · simp [quadNorm]
        · dsimp [quadNorm]; field_simp [hy]; ring
      have h0 (x y : k) : (0 : k) =
          x * (-0 / quadNorm t d y 0) + 0 * ((y + t * 0) / quadNorm t d y 0) +
            t * 0 * (-0 / quadNorm t d y 0) := by ring
      ext
      · exact (Rat.cast_def q).trans (hdiv _ _)
      · exact h0 _ _
    nnratCast_def q := by
      have hdiv (x y : k) : x / y =
          x * ((y + t * 0) / quadNorm t d y 0) - d * 0 * (-0 / quadNorm t d y 0) := by
        rcases eq_or_ne y 0 with rfl | hy
        · simp [quadNorm]
        · dsimp [quadNorm]; field_simp [hy]; ring
      have h0 (x y : k) : (0 : k) =
          x * (-0 / quadNorm t d y 0) + 0 * ((y + t * 0) / quadNorm t d y 0) +
            t * 0 * (-0 / quadNorm t d y 0) := by ring
      ext
      · exact (NNRat.cast_def q).trans (hdiv _ _)
      · exact h0 _ _
    nnqsmul q a := ⟨(q : k) * a.fst, (q : k) * a.snd⟩
    qsmul q a := ⟨(q : k) * a.fst, (q : k) * a.snd⟩
    nnqsmul_def q a := by
      ext
      · change (q : k) * a.fst = (q : k) * a.fst - d * 0 * a.snd; ring
      · change (q : k) * a.snd = (q : k) * a.snd + 0 * a.fst + t * 0 * a.snd; ring
    qsmul_def q a := by
      ext
      · change (q : k) * a.fst = (q : k) * a.fst - d * 0 * a.snd; ring
      · change (q : k) * a.snd = (q : k) * a.snd + 0 * a.fst + t * 0 * a.snd; ring }

def quadPairEquivProd {k : Type*} (t d : k) : QuadPair t d ≃ k × k where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def quadPairEmbed {k : Type*} [CommRing k] (t d : k) : k →+* QuadPair t d where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

end QuadPairInst

omit [IsTotallyReal F] in
lemma not_isRoot_of_irreducible_quad {k : Type*} [Field k] {t d : k}
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d :
      Polynomial k)) (x : k) : x ^ 2 - t * x + d ≠ 0 := by
  intro hx
  let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d
  have hroot : P.IsRoot x := by simpa [P] using hx
  have hdvd : Polynomial.X - Polynomial.C x ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨q, hq⟩
  have hP_deg : P.natDegree = 2 := by
    have hlt : (Polynomial.C t * Polynomial.X - Polynomial.C d : Polynomial k).natDegree < 2 := by
      have h1 : (Polynomial.C t * Polynomial.X - Polynomial.C d : Polynomial k).natDegree ≤
          max (Polynomial.C t * Polynomial.X : Polynomial k).natDegree (Polynomial.C d).natDegree :=
        Polynomial.natDegree_sub_le _ _
      have h2 : (Polynomial.C t * Polynomial.X : Polynomial k).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h3 : (Polynomial.C d : Polynomial k).natDegree = 0 := by simp
      omega
    rw [show P = Polynomial.X ^ 2 - (Polynomial.C t * Polynomial.X - Polynomial.C d) by ring,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt)]
    simp
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hq_ne : q ≠ 0 := fun h0 ↦ hP_ne (by rw [hq, h0, mul_zero])
  have hdeg : (Polynomial.X - Polynomial.C x).natDegree + q.natDegree = 2 := by
    rw [← hP_deg, hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq_ne]
  have hxdeg : (Polynomial.X - Polynomial.C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hqdeg : q.natDegree = 1 := by omega
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
