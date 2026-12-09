module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Level structure of `quadRamBaseSubgroup`

Let `R = quadRamSet F d` be the (finite) set of places of `F` below a place of `F(√d)` of
ramification index `2`, `𝔪 = quadRamModulus F d 𝔫 = 𝔫 * ∏_{v ∈ R} v` and
`quadRamCore F d 𝔫 = K₁(𝔪) ⊓ quadRamBaseSubgroup F d 𝔫`.

* `quadRamSet_finite`, `isOpen_quadRamBaseSubgroup`, `isCompact_quadRamBaseSubgroup`,
  `isOpen_quadRamCore`, `isCompact_quadRamCore`.
* `quadRamSignInt v : GL₂(Ô) →* ℤˣ`: quadratic residue character of the determinant at `v`.
* `integralGL_mem_quadRamBaseSubgroup_iff`: on `K₁(𝔪)`, membership in `quadRamBaseSubgroup` is the
  vanishing of the sign characters at all `v ∈ R`.
* `quadRamCore_conj_mem`, `sq_mem_quadRamCore`, `mem_quadRamCore_of_diag_eq`: `quadRamCore` is
  normal in `K₁(𝔪)` with quotient of exponent `2`, and contains the scalar matrices of `K₁(𝔪)`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section Local

variable {F : Type} [Field F] [NumberField F]

/-- Evaluation `Ô → 𝓞_v` at a finite place and its reduction `Ô → k_v`. -/
def integralEval (v : New.FinPlace F) : integralAdeles (𝓞 F) F →+* New.LocInt v where
  toFun x := ⟨(x : New.𝔸f F) v, mem_integralAdeles.mp x.2 v⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def integralRes (v : New.FinPlace F) : integralAdeles (𝓞 F) F →+* New.ResField v :=
  (IsLocalRing.residue (New.LocInt v)).comp (integralEval v)

lemma map_eval_integralGL (v : New.FinPlace F) (M : GL (Fin 2) (integralAdeles (𝓞 F) F)) :
    Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (integralGL F (Fin 2) M) =
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))
        (Matrix.GeneralLinearGroup.map (integralEval v) M) := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.map_apply, integralGL_apply]
  rfl

lemma eval_integralGL_mem_localRamBase_iff (v : New.FinPlace F)
    (M : GL (Fin 2) (integralAdeles (𝓞 F) F)) :
    Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (integralGL F (Fin 2) M) ∈
        localRamBaseSubgroup v ↔
      Matrix.GeneralLinearGroup.map (integralRes v) M ∈ resRamSubgroup (New.ResField v) := by
  have hinj : Function.Injective
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap (New.LocInt v) (New.LocField v))) :=
    fun A B h ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ by
      have h1 : (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) A).1 i j
          = (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) B).1 i j :=
        by rw [h]
      rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply] at h1
      exact Subtype.ext h1
  rw [map_eval_integralGL, localRamBaseSubgroup, Subgroup.mem_map_iff_mem hinj, Subgroup.mem_comap,
    integralRes, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

lemma integralRes_eq_zero {𝔪 : (Ideal (𝓞 F))⁰} {v : New.FinPlace F} (hv : 𝔪.1 ≤ v.asIdeal)
    {x : integralAdeles (𝓞 F) F} (hx : x ∈ completedIdeal F 𝔪.1) : integralRes v x = 0 := by
  have hval := mem_completedIdeal_iff_forall_val.mp hx v
  have hcount : 1 ≤ FractionalIdeal.count F v (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h0 := FractionalIdeal.count_coeIdeal_nonneg F v 𝔪.1
    have hne : FractionalIdeal.count F v (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := fun h ↦
      (FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔪)).mp h (Ideal.dvd_iff_le.mpr hv)
    omega
  have hlt : Valued.v ((x : New.𝔸f F) v) < 1 :=
    hval.trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
  change IsLocalRing.residue (New.LocInt v) (integralEval v x) = 0
  refine (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
    (mem_nonunits_iff.mpr fun hu ↦ ?_))
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hy' : (x : New.𝔸f F) v * (y : New.LocField v) = 1 := congrArg Subtype.val hy
  have hyle : Valued.v (y : New.LocField v) ≤ 1 := by
    have := y.2; rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at this
  have h1 := congrArg Valued.v hy'
  rw [map_mul, map_one] at h1
  exact absurd h1 (ne_of_lt ((mul_le_mul_of_nonneg_left hyle zero_le).trans_lt
    (by simpa using hlt)))

/-- Quadratic residue character of the determinant at `v`, on `GL₂(Ô)`. -/
def quadRamSignInt (v : New.FinPlace F) : GL (Fin 2) (integralAdeles (𝓞 F) F) →* ℤˣ :=
  letI := Fintype.ofFinite (New.ResField v)
  (quadraticChar (New.ResField v)).toUnitHom.comp
    (Matrix.GeneralLinearGroup.det.comp (Matrix.GeneralLinearGroup.map (integralRes v)))

/-- On `K₁(𝔪)` with `v ∣ 𝔪`: the local component lies in `localRamBaseSubgroup v` iff the upper-left
residue is a square. -/
lemma eval_mem_localRamBase_iff_isSquare {𝔪 : (Ideal (𝓞 F))⁰} {v : New.FinPlace F}
    (hv : 𝔪.1 ≤ v.asIdeal) {M : GL (Fin 2) (integralAdeles (𝓞 F) F)}
    (hM : M ∈ TauCeti.GL2K1 (completedIdeal F 𝔪.1)) :
    Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (integralGL F (Fin 2) M) ∈
        localRamBaseSubgroup v ↔ IsSquare (integralRes v (M.1 0 0)) := by
  rw [eval_integralGL_mem_localRamBase_iff]
  obtain ⟨h10, h11⟩ := TauCeti.GL2K1.mem_iff.mp hM
  set N := Matrix.GeneralLinearGroup.map (integralRes v) M with hN
  have hN00 : N.1 0 0 = integralRes v (M.1 0 0) := rfl
  have hN10 : N.1 1 0 = 0 := integralRes_eq_zero hv h10
  have hN11 : N.1 1 1 = 1 := by
    have h := integralRes_eq_zero hv h11; rwa [map_sub, map_one, sub_eq_zero] at h
  have hne : N.1 0 0 ≠ 0 := fun h0 ↦ N.det.ne_zero (by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, hN10]; ring)
  rw [← hN00]
  change (N.1 1 0 = 0 ∧ (∃ u : (New.ResField v)ˣ, N.1 0 0 = u.1 ^ 2) ∧
    ∃ u : (New.ResField v)ˣ, N.1 1 1 = u.1 ^ 2) ↔ _
  constructor
  · rintro ⟨-, ⟨u, hu⟩, -⟩; exact ⟨u.1, by rw [hu, sq]⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h ↦ hne (by rw [hr, h, mul_zero])
    exact ⟨hN10, ⟨Units.mk0 r hr0, by rw [hr, sq]; rfl⟩, ⟨1, by rw [hN11]; simp⟩⟩

lemma quadRamSignInt_eq_one_iff {𝔪 : (Ideal (𝓞 F))⁰} {v : New.FinPlace F}
    (hv : 𝔪.1 ≤ v.asIdeal) {M : GL (Fin 2) (integralAdeles (𝓞 F) F)}
    (hM : M ∈ TauCeti.GL2K1 (completedIdeal F 𝔪.1)) :
    quadRamSignInt v M = 1 ↔ IsSquare (integralRes v (M.1 0 0)) := by
  let _ := Fintype.ofFinite (New.ResField v)
  obtain ⟨h10, h11⟩ := TauCeti.GL2K1.mem_iff.mp hM
  set N := Matrix.GeneralLinearGroup.map (integralRes v) M with hN
  have hN10 : N.1 1 0 = 0 := integralRes_eq_zero hv h10
  have hN11 : N.1 1 1 = 1 := by
    have h := integralRes_eq_zero hv h11; rwa [map_sub, map_one, sub_eq_zero] at h
  have hdet : (N.det : New.ResField v) = integralRes v (M.1 0 0) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hN10, hN11, mul_one, mul_zero,
      sub_zero]; rfl
  have hsign : ((quadRamSignInt v M : ℤˣ) : ℤ) = quadraticChar (New.ResField v) (N.det : _) :=
    MulChar.coe_toUnitHom _ _
  rw [← Units.val_inj, hsign, Units.val_one, quadraticChar_one_iff_isSquare N.det.ne_zero, hdet]

end Local

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Places of `F` below a place of `F(√d)` of ramification index `2`. -/
def quadRamSet (d : ℕ) : Set (New.FinPlace F) :=
  {v | ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧
    w.asIdeal.ramificationIdx (𝓞 F) = 2}

theorem quadRamSet_finite (d : ℕ) : (quadRamSet F d).Finite := by
  refine (NumberField.Chebotarev.ramifiedPrimes F (quadExtField F d)).finite_toSet.subset ?_
  rintro v ⟨w, rfl, he⟩
  rw [Finset.mem_coe, NumberField.Chebotarev.mem_ramifiedPrimes_iff]
  intro hur
  have hlo : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have hu : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := hur w.asIdeal
  rw [Ideal.ramificationIdx_eq_one_of_isUnramifiedAt] at he
  omega

/-- The modulus `𝔪 = 𝔫 * ∏_{v ∈ R} v`. -/
def quadRamModulus (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ :=
  𝔫 * prodIdeal (quadRamSet_finite F d).toFinset

theorem quadRamModulus_le (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (quadRamModulus F d 𝔫).1 ≤ 𝔫.1 :=
  Ideal.mul_le_left (I := 𝔫.1) (J := (prodIdeal (quadRamSet_finite F d).toFinset).1)

theorem quadRamModulus_le_asIdeal (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {v : New.FinPlace F}
    (hv : v ∈ quadRamSet F d) : (quadRamModulus F d 𝔫).1 ≤ v.asIdeal := by
  have h : (prodIdeal (quadRamSet_finite F d).toFinset).1 =
      ∏ u ∈ (quadRamSet_finite F d).toFinset, u.asIdeal :=
    Submonoid.coe_finsetProd _ _ _
  refine (Ideal.mul_le_right (I := 𝔫.1)
    (J := (prodIdeal (quadRamSet_finite F d).toFinset).1)).trans (Ideal.le_of_dvd ?_)
  rw [h]
  exact Finset.dvd_prod_of_mem _ ((quadRamSet_finite F d).mem_toFinset.mpr hv)

theorem quadRamModulus_ne_bot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (quadRamModulus F d 𝔫).1 ≠ ⊥ := by
  simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (quadRamModulus F d 𝔫).2

theorem principalLevel_le_quadRamBaseSubgroup (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    principalLevel F (Fin 2) (quadRamModulus F d 𝔫).1 ≤ quadRamBaseSubgroup F d 𝔫 := by
  intro g hg
  refine Subgroup.mem_inf.mpr ⟨level1_mono F (quadRamModulus_le F d 𝔫)
    (principalLevel_le_level1 F _ hg), ?_⟩
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  intro v hv
  obtain ⟨M, hM, rfl⟩ := Subgroup.mem_map.mp ((principalLevel_eq_map_ker F (Fin 2) _).le hg)
  rw [eval_integralGL_mem_localRamBase_iff]
  have hM' := (Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hM
  have h1 : Matrix.GeneralLinearGroup.map (integralRes v) M = 1 := by
    ext i j
    have h := integralRes_eq_zero (quadRamModulus_le_asIdeal F d 𝔫 hv) (hM' i j)
    rw [map_sub, sub_eq_zero] at h
    change integralRes v (M.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (New.ResField v)) i j
    rw [h, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [h1]; exact one_mem _

theorem isOpen_quadRamBaseSubgroup (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsOpen (quadRamBaseSubgroup F d 𝔫 : Set (GL (Fin 2) (New.𝔸f F))) :=
  Subgroup.isOpen_mono (principalLevel_le_quadRamBaseSubgroup F d 𝔫)
    (isOpen_principalLevel F (Fin 2) (quadRamModulus_ne_bot F d 𝔫))

theorem isCompact_quadRamBaseSubgroup (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsCompact (quadRamBaseSubgroup F d 𝔫 : Set (GL (Fin 2) (New.𝔸f F))) :=
  (isCompact_level1 F 𝔫.1).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_quadRamBaseSubgroup F d 𝔫)) fun _ h ↦ h.1

/-- `K'' = K₁(𝔪) ⊓ K_ram`. -/
def quadRamCore (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) (New.𝔸f F)) :=
  K1 (quadRamModulus F d 𝔫) ⊓ quadRamBaseSubgroup F d 𝔫

theorem quadRamCore_le_K1 (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    quadRamCore F d 𝔫 ≤ K1 (quadRamModulus F d 𝔫) := inf_le_left

theorem quadRamCore_le (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    quadRamCore F d 𝔫 ≤ quadRamBaseSubgroup F d 𝔫 := inf_le_right

theorem K1_quadRamModulus_le (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    K1 (quadRamModulus F d 𝔫) ≤ K1 𝔫 := level1_mono F (quadRamModulus_le F d 𝔫)

theorem isOpen_quadRamCore (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsOpen (quadRamCore F d 𝔫 : Set (GL (Fin 2) (New.𝔸f F))) :=
  Subgroup.isOpen_mono (le_inf (principalLevel_le_level1 F _)
    (principalLevel_le_quadRamBaseSubgroup F d 𝔫))
    (isOpen_principalLevel F (Fin 2) (quadRamModulus_ne_bot F d 𝔫))

theorem isCompact_quadRamCore (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsCompact (quadRamCore F d 𝔫 : Set (GL (Fin 2) (New.𝔸f F))) :=
  (isCompact_level1 F (quadRamModulus F d 𝔫).1).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_quadRamCore F d 𝔫)) fun _ h ↦ h.1

/-- On `K₁(𝔪)`, membership in `quadRamBaseSubgroup` is the triviality of all sign characters. -/
theorem integralGL_mem_quadRamBaseSubgroup_iff (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {M : GL (Fin 2) (integralAdeles (𝓞 F) F)}
    (hM : M ∈ TauCeti.GL2K1 (completedIdeal F (quadRamModulus F d 𝔫).1)) :
    integralGL F (Fin 2) M ∈ quadRamBaseSubgroup F d 𝔫 ↔
      ∀ v ∈ quadRamSet F d, quadRamSignInt v M = 1 := by
  have hK1 : integralGL F (Fin 2) M ∈ K1 𝔫 :=
    K1_quadRamModulus_le F d 𝔫 ((level1_def F _).ge (Subgroup.mem_map_of_mem _ hM))
  simp only [quadRamBaseSubgroup, Subgroup.mem_inf, hK1, true_and, Subgroup.mem_iInf,
    Subgroup.mem_comap]
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  rw [eval_mem_localRamBase_iff_isSquare (quadRamModulus_le_asIdeal F d 𝔫 hv) hM,
    quadRamSignInt_eq_one_iff (quadRamModulus_le_asIdeal F d 𝔫 hv) hM]

theorem mem_quadRamCore_iff (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {M : GL (Fin 2) (integralAdeles (𝓞 F) F)}
    (hM : M ∈ TauCeti.GL2K1 (completedIdeal F (quadRamModulus F d 𝔫).1)) :
    integralGL F (Fin 2) M ∈ quadRamCore F d 𝔫 ↔
      ∀ v ∈ quadRamSet F d, quadRamSignInt v M = 1 := by
  rw [quadRamCore, Subgroup.mem_inf, integralGL_mem_quadRamBaseSubgroup_iff F d 𝔫 hM]
  exact and_iff_right ((level1_def F _).ge (Subgroup.mem_map_of_mem _ hM))

/-- `quadRamCore` is normal in `K₁(𝔪)`. -/
theorem quadRamCore_conj_mem (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {g k : GL (Fin 2) (New.𝔸f F)}
    (hg : g ∈ K1 (quadRamModulus F d 𝔫)) (hk : k ∈ quadRamCore F d 𝔫) :
    g * k * g⁻¹ ∈ quadRamCore F d 𝔫 := by
  obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp ((level1_def F _).le hg)
  obtain ⟨B, hB, rfl⟩ := Subgroup.mem_map.mp ((level1_def F _).le hk.1)
  have hmem : A * B * A⁻¹ ∈ TauCeti.GL2K1 (completedIdeal F (quadRamModulus F d 𝔫).1) :=
    mul_mem (mul_mem hA hB) (inv_mem hA)
  rw [← map_inv, ← map_mul, ← map_mul, mem_quadRamCore_iff F d 𝔫 hmem]
  intro v hv
  rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  exact (mem_quadRamCore_iff F d 𝔫 hB).mp hk v hv

/-- `K₁(𝔪) / quadRamCore` has exponent `2`. -/
theorem sq_mem_quadRamCore (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {g : GL (Fin 2) (New.𝔸f F)}
    (hg : g ∈ K1 (quadRamModulus F d 𝔫)) : g ^ 2 ∈ quadRamCore F d 𝔫 := by
  obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp ((level1_def F _).le hg)
  rw [← map_pow, mem_quadRamCore_iff F d 𝔫 (pow_mem hA 2)]
  intro v _
  rw [map_pow, Int.units_sq]

/-- Elements of `K₁(𝔪)` with equal diagonal entries (e.g. scalars) lie in `quadRamCore`. -/
theorem mem_quadRamCore_of_diag_eq (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {g : GL (Fin 2) (New.𝔸f F)}
    (hg : g ∈ K1 (quadRamModulus F d 𝔫)) (hdiag : g.1 0 0 = g.1 1 1) :
    g ∈ quadRamCore F d 𝔫 := by
  obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp ((level1_def F _).le hg)
  rw [mem_quadRamCore_iff F d 𝔫 hA]
  intro v hv
  have hv' := quadRamModulus_le_asIdeal F d 𝔫 hv
  rw [quadRamSignInt_eq_one_iff hv' hA]
  have h00 : A.1 0 0 = A.1 1 1 :=
    Subtype.ext ((integralGL_apply A 0 0).symm.trans (hdiag.trans (integralGL_apply A 1 1)))
  have h11 : integralRes v (A.1 1 1) = 1 := by
    have h := integralRes_eq_zero hv' (TauCeti.GL2K1.mem_iff.mp hA).2
    rwa [map_sub, map_one, sub_eq_zero] at h
  rw [h00, h11]; exact ⟨1, by simp⟩

end Lib.HilbertGalois
