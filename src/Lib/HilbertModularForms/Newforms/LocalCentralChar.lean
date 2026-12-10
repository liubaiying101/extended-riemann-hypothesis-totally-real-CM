module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Local central character and smoothness on `localSubrep 𝔭 f`

Establishes:
1. Openness of `localPrincipalCong 𝔭 m` and valuation characterization `mem_localPrincipalCong_iff`.
2. Local central character: `R(singlePlaceGL 𝔭 (scalar z)) f = localCentralChar ψ 𝔭 z • f`.
3. Smoothness of `localSubrep 𝔭 f`: every vector is fixed by `localPrincipalCong 𝔭 m` for
   sufficiently large `m`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Local principal congruence subgroup `K(𝔭^m)_𝔭 ≤ GL₂(F_𝔭)` pulled back along `singlePlaceGL 𝔭`. -/
def localPrincipalCong (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    Subgroup (GL (Fin 2) (New.LocField 𝔭)) :=
  (principalLevel F (Fin 2) (𝔭.asIdeal ^ m)).comap (singlePlaceGL 𝔭)

/-- Local `K₁(𝔫)_𝔭 ≤ GL₂(F_𝔭)` pulled back along `singlePlaceGL 𝔭`. -/
def localK1 (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Subgroup (GL (Fin 2) (New.LocField 𝔭)) :=
  (K1 𝔫).comap (singlePlaceGL 𝔭)

lemma singlePlaceGL_apply_self (𝔭 : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin 2) (New.LocField 𝔭)) (i j : Fin 2) :
    ((singlePlaceGL 𝔭 g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 = g.1 i j := by
  classical change (if h : 𝔭 = 𝔭 then h ▸ g.1 i j else _) = g.1 i j; simp only [↓reduceDIte]

lemma singlePlaceGL_apply_ne (𝔭 : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin 2) (New.LocField 𝔭)) (i j : Fin 2) {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔭) :
    ((singlePlaceGL 𝔭 g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      if i = j then 1 else 0 := by
  classical change (if h : v = 𝔭 then h ▸ g.1 i j else if i = j then 1 else 0) = _; rw [dite_eq_right hv]

private lemma singlePlaceGL_eq_ofAdicCompletionGL (𝔭 : HeightOneSpectrum (𝓞 F)) :
    singlePlaceGL 𝔭 = ofAdicCompletionGL F 𝔭 := by
  refine MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_
  have hmat : ((ofAdicCompletionGL F 𝔭 g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
      FiniteAdeleRing.single F 𝔭 (g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) +
      (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j := by
    rw [coe_ofAdicCompletionGL, ofAdicCompletionMatrix_apply]; rfl
  rw [hmat, FiniteAdeleRing.add_apply]
  by_cases hv : v = 𝔭
  · rw [hv, singlePlaceGL_apply_self, single_apply_self]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · rw [singlePlaceGL_apply_ne 𝔭 g i j hv, single_apply_of_ne hv, zero_add]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma count_pow_self (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    FractionalIdeal.count F 𝔭 ((𝔭.asIdeal ^ m : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = m := by
  induction m with
  | zero => simp [FractionalIdeal.count_one]
  | succ m ih =>
    have hne : (𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using 𝔭.ne_bot
    rw [pow_succ, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul F 𝔭
      (by simpa using pow_ne_zero m 𝔭.ne_bot) hne, ih, FractionalIdeal.count_self F 𝔭]
    omega

lemma mem_localPrincipalCong_iff {𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    {u : GL (Fin 2) (New.LocField 𝔭)} :
    u ∈ localPrincipalCong 𝔭 m ↔
      (∀ i j, u.1 i j ∈ New.LocInt 𝔭) ∧ (∀ i j, u⁻¹.1 i j ∈ New.LocInt 𝔭) ∧
      ∀ i j, Valued.v (u.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) ≤
        WithZero.exp (-(m : ℤ)) := by
  rw [localPrincipalCong, Subgroup.mem_comap, mem_principalLevel_iff]
  have hpow : 𝔭.asIdeal ^ m ≠ ⊥ := pow_ne_zero m 𝔭.ne_bot
  constructor
  · rintro ⟨hu_int, huinv_int, hcong⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa [singlePlaceGL_apply_self] using mem_integralAdeles.mp (hu_int i j) 𝔭
    · have h := mem_integralAdeles.mp (huinv_int i j) 𝔭
      rw [← map_inv (singlePlaceGL 𝔭) u, singlePlaceGL_apply_self] at h; exact h
    · have hval := valued_le_of_mem_completedIdeal (v := 𝔭) (k := m) le_rfl (hcong i j)
      have h1 : ((1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j : 𝔸ᶠ[𝓞 F, F]) 𝔭 =
          (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j := by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      simpa [singlePlaceGL_apply_self, h1] using hval
  · rintro ⟨hu_int, huinv_int, hcong⟩
    have hent : ∀ i j,
        ((singlePlaceGL 𝔭 u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
          integralAdeles (𝓞 F) F := fun i j ↦ by
      rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
      · rw [hv, singlePlaceGL_apply_self]; exact hu_int i j
      · rw [singlePlaceGL_apply_ne 𝔭 u i j hv]; split_ifs <;> simp [one_mem, zero_mem]
    refine ⟨hent, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [← map_inv (singlePlaceGL 𝔭) u, mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
      · rw [hv, singlePlaceGL_apply_self]; exact huinv_int i j
      · rw [singlePlaceGL_apply_ne 𝔭 u⁻¹ i j hv]; split_ifs <;> simp [one_mem, zero_mem]
    · rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hpow]
      have hsingle : (⟨_, hent i j⟩ - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j :
          integralAdeles (𝓞 F) F).1 = FiniteAdeleRing.single F 𝔭
            (u.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) := by
        apply FiniteAdeleRing.ext F; intro v
        have h1 : ∀ w : HeightOneSpectrum (𝓞 F),
            ((1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j : 𝔸ᶠ[𝓞 F, F]) w =
            (1 : Matrix (Fin 2) (Fin 2) (w.adicCompletion F)) i j := fun w ↦ by
          by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        by_cases hv : v = 𝔭
        · rw [hv, Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, singlePlaceGL_apply_self,
            single_apply_self, h1 𝔭]
        · rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, singlePlaceGL_apply_ne 𝔭 u i j hv,
            single_apply_of_ne hv, h1 v]
          by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      rw [hsingle, single_mem_finiteAdelicIdeal_iff, FractionalIdeal.coe_mk0]
      exact (count_pow_self 𝔭 m).symm ▸ hcong i j

lemma localPrincipalCong_antitone (𝔭 : HeightOneSpectrum (𝓞 F)) {a b : ℕ} (hab : a ≤ b) :
    localPrincipalCong 𝔭 b ≤ localPrincipalCong 𝔭 a :=
  Subgroup.comap_mono (principalLevel_mono _ _ (Ideal.pow_le_pow_right hab))

theorem isOpen_localPrincipalCong (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    IsOpen (localPrincipalCong 𝔭 m : Set (GL (Fin 2) (New.LocField 𝔭))) :=
  (isOpen_principalLevel F (Fin 2) (pow_ne_zero m 𝔭.ne_bot)).preimage
    (singlePlaceGL_eq_ofAdicCompletionGL 𝔭 ▸ continuous_ofAdicCompletionGL 𝔭)

lemma exists_localPrincipalCong_subset_of_isOpen {𝔭 : HeightOneSpectrum (𝓞 F)}
    {U : Set (GL (Fin 2) (New.LocField 𝔭))} (hU : IsOpen U)
    (h1 : (1 : GL (Fin 2) (New.LocField 𝔭)) ∈ U) :
    ∃ m : ℕ, 1 ≤ m ∧ (localPrincipalCong 𝔭 m : Set (GL (Fin 2) (New.LocField 𝔭))) ⊆ U := by
  have hnhds : U ∈ nhds (1 : GL (Fin 2) (New.LocField 𝔭)) := hU.mem_nhds h1
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hnhds
  rcases hnhds with ⟨S, hS, hSU⟩
  simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one] at hS
  rw [mem_nhds_prod_iff'] at hS
  rcases hS with ⟨V, W, hV, h1V, hW, h1W, hVW⟩
  let I₁ : Fin 2 → Fin 2 → New.LocField 𝔭 := (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭))
  have hV' : IsOpen (V : Set (Fin 2 → Fin 2 → New.LocField 𝔭)) := hV
  have hW' : IsOpen (MulOpposite.op ⁻¹' W : Set (Fin 2 → Fin 2 → New.LocField 𝔭)) :=
    hW.preimage MulOpposite.continuous_op
  obtain ⟨B₁, hB₁, hB₁V⟩ := (isOpen_pi_iff'.mp hV') I₁ h1V
  obtain ⟨B₂, hB₂, hB₂W⟩ := (isOpen_pi_iff'.mp hW') I₁ h1W
  choose C₁ hC₁ hC₁B using fun i : Fin 2 ↦ (isOpen_pi_iff'.mp (hB₁ i).1) (I₁ i) (hB₁ i).2
  choose C₂ hC₂ hC₂B using fun i : Fin 2 ↦ (isOpen_pi_iff'.mp (hB₂ i).1) (I₁ i) (hB₂ i).2
  choose γ hγ using fun i j : Fin 2 ↦
    Valued.mem_nhds.mp (((hC₁ i j).1.inter (hC₂ i j).1).mem_nhds ⟨(hC₁ i j).2, (hC₂ i j).2⟩)
  let n : Fin 2 → Fin 2 → ℤ := fun i j ↦
    WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding (γ i j).1)
  let m : ℕ := 1 + Finset.univ.sup fun p : Fin 2 × Fin 2 ↦ (1 - n p.1 p.2).toNat
  have hbound : ∀ g ∈ localPrincipalCong 𝔭 m, ∀ i j : Fin 2, g.1 i j ∈ C₁ i j ∧ g.1 i j ∈ C₂ i j := by
    intro g hg i j
    have hlt : Valued.v (g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) <
        MonoidWithZeroHom.ValueGroup₀.embedding (γ i j).1 := by
      have hn : -(m : ℤ) < n i j := by
        have hsup : (1 - n i j).toNat ≤ m - 1 := by
          simpa [m] using Finset.le_sup (f := fun p : Fin 2 × Fin 2 ↦ (1 - n p.1 p.2).toNat)
            (Finset.mem_univ (i, j))
        omega
      have hne0 : MonoidWithZeroHom.ValueGroup₀.embedding (γ i j).1 ≠ 0 := fun h0 ↦
        Units.ne_zero (γ i j) (MonoidWithZeroHom.ValueGroup₀.embedding_injective (by simp at h0))
      calc Valued.v (g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j)
          ≤ WithZero.exp (-(m : ℤ)) := (mem_localPrincipalCong_iff.mp hg).2.2 i j
        _ < WithZero.exp (n i j) := WithZero.exp_lt_exp.mpr hn
        _ = MonoidWithZeroHom.ValueGroup₀.embedding (γ i j).1 := WithZero.exp_log hne0
    exact hγ i j ((Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr hlt)
  refine ⟨m, Nat.le_add_right 1 _, fun u hu ↦ hSU (hVW ⟨?_, ?_⟩)⟩
  · exact hB₁V (show (u.1 : Fin 2 → Fin 2 → New.LocField 𝔭) ∈ Set.univ.pi B₁ from
      fun i _ ↦ hC₁B i (fun j _ ↦ (hbound u hu i j).1))
  · exact hB₂W (show (u⁻¹.1 : Fin 2 → Fin 2 → New.LocField 𝔭) ∈ Set.univ.pi B₂ from
      fun i _ ↦ hC₂B i (fun j _ ↦ (hbound u⁻¹ ((localPrincipalCong 𝔭 m).inv_mem hu) i j).2))

section TotallyReal

variable [NumberField.IsTotallyReal F]

private lemma rightTranslate_scalarGL_eq_self_of_isTotallyPositive {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪)) {γ : Fˣ}
    (hpos : NumberField.IsTotallyPositive (γ : F)) :
    rightTranslate (scalarGL (unitEmbedding (𝓞 F) F γ)) f = f := by
  let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
  have hγ_pos : γ_mat ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; simp [γ_mat, sq]
  have hdiag : diagEmb γ_mat = scalarGL (unitEmbedding (𝓞 F) F γ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, unitEmbedding_apply]
  have hsm : ∀ z : HilbertHalfSpace F, γ_mat • z = z := fun z ↦ by
    ext w; rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp [toGLReal, γ_mat, sq])]
    simp [toGLReal, γ_mat, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hnp : 0 < Algebra.norm ℚ (γ : F) := NumberField.norm_pos_of_isTotallyPositive γ.ne_zero hpos
  ext z x; have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ_mat hγ_pos x) z
  simp only [slash, γ_mat, automorphyFactor_scalar, hnp, ↓reduceIte, one_mul] at haut
  rw [hsm, hdiag, show scalarGL (unitEmbedding (𝓞 F) F γ) * x =
    x * scalarGL (unitEmbedding (𝓞 F) F γ) by
      ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]] at haut
  simpa [rightTranslate] using haut

/-- Local central character action at `𝔭` on `CuspFormsChar k 𝔫 ψ`. -/
theorem rightTranslate_singlePlace_scalar_eq_localCentralChar
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ)
    (z : (New.LocField 𝔭)ˣ) :
    rightTranslate (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) f =
      (localCentralChar ψ 𝔭 z : ℂ) • f := by
  let x : IdeleGroup (𝓞 F) F := IdeleGroup.ofAdicCompletion (𝓞 F) F 𝔭 z
  have hscal : singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
      scalarGL (IdeleGroup.toFiniteIdele (𝓞 F) F x) := by
    apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
    rw [IdeleGroup.toFiniteIdele_ofAdicCompletion]
    by_cases hv : v = 𝔭
    · subst hv; rw [singlePlaceGL_apply_self]; by_cases hij : i = j <;> simp [scalarGL, hij]
    · rw [singlePlaceGL_apply_ne 𝔭 _ i j hv]; by_cases hij : i = j <;> simp [scalarGL, hij, hv]
  obtain ⟨α, hα⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup (narrowRayModulus 𝔫) x
  let y : IdeleGroup (𝓞 F) F := IdeleGroup.unitEmbedding (𝓞 F) F α * x
  have hpos : NumberField.IsTotallyPositive (α : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hinf := (mem_ideleCongrOneSubgroup_iff.mp hα).2 ⟨w, hw⟩ (mem_narrowModulus_infinitePart _)
    have hcoord : w.ideleInfiniteCoord y = Units.map (algebraMap F w.Completion).toMonoidHom α := by
      rw [map_mul, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, mul_one,
        InfinitePlace.ideleInfiniteCoord_unitEmbedding]
    rw [hcoord] at hinf
    simpa [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe] using hinf
  have hpos_inv : NumberField.IsTotallyPositive ((α⁻¹ : Fˣ) : F) :=
    NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
      simpa [map_inv₀] using inv_pos.mpr (NumberField.isTotallyPositive_iff.mp hpos w hw)
  let I : idealsPrimeTo (narrowRayModulus 𝔫) :=
    ⟨toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 F) F y),
      toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hα⟩
  have hchar : localCentralChar ψ 𝔭 z = ψ (rayClassMk (narrowRayModulus 𝔫) I) := by
    simp only [localCentralChar, MonoidHom.comp_apply, IdeleClassGroup.ofAdicCompletion_apply]
    have hmk : (x : IdeleClassGroup (𝓞 F) F) = (y : IdeleClassGroup (𝓞 F) F) := by
      change (x : IdeleClassGroup (𝓞 F) F) =
        ((IdeleGroup.unitEmbedding (𝓞 F) F α * x : IdeleGroup _ _) : _)
      rw [mul_comm (IdeleGroup.unitEmbedding (𝓞 F) F α) x]
      exact (QuotientGroup.mk_mul_of_mem x (MonoidHom.mem_range.mpr ⟨α, rfl⟩)).symm
    change HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) ψ (x : IdeleClassGroup (𝓞 F) F) = _
    rw [hmk, HeckeCharacter.ofRayClassCharacter_apply, rayClassQuotient_mk_of_mem hα]
  let y_f : 𝔸ᶠ[𝓞 F, F]ˣ := IdeleGroup.toFiniteIdele (𝓞 F) F y
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 I)⁻¹ * y_f
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
      toFractionalIdeal_primeToIdele 𝔫 I, inv_mul_cancel]
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [mem_completedIdeal_iff_forall_val]; intro v
    change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = (v.ideleFiniteCoord y : v.adicCompletion F) := by
        simp [u, y_f, primeToIdele_apply_eq_one 𝔫 I hv, HeightOneSpectrum.coe_ideleFiniteCoord]
      have hval := (mem_ideleCongrOneSubgroup_iff.mp hα).1 v hv
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      rw [huv, FractionalIdeal.count_coeIdeal F v (ne_zero_ideal0 𝔫)]; exact hval
    · rw [count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (sub_mem (mem_integralAdeles.mp (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1 v)
          (one_mem _))
  have hx_eq : IdeleGroup.toFiniteIdele (𝓞 F) F x =
      unitEmbedding (𝓞 F) F α⁻¹ * (primeToIdele 𝔫 I * u) := by
    have hy_f : y_f = unitEmbedding (𝓞 F) F α * IdeleGroup.toFiniteIdele (𝓞 F) F x := by
      simp [y_f, y, map_mul, IdeleGroup.toFiniteIdele_unitEmbedding]
    rw [show primeToIdele 𝔫 I * u = y_f by simp [u], hy_f, ← mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [hscal, hx_eq, map_mul, map_mul, hchar]
  have hf_mod : f ∈ ModularForms k (K1 𝔫) := (CuspFormsChar_le_CuspForms k 𝔫 ψ hf).1
  have h1 : rightTranslate (scalarGL (primeToIdele 𝔫 I) * scalarGL u) f =
      (ψ (rayClassMk (narrowRayModulus 𝔫) I) : ℂ) • f := by
    have hdiam := (Submodule.mem_iInf _).1 hf.1.2 I
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hdiam
    ext w g; change f w (g * (scalarGL (primeToIdele 𝔫 I) * scalarGL u)) = _
    rw [← mul_assoc, mem_invariantSubmodule_iff.mp hf_mod.1.1.2 _
      (scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem)]
    exact congrFun (congrFun hdiam w) g
  have hcomp : rightTranslate (scalarGL (unitEmbedding (𝓞 F) F α⁻¹) *
      (scalarGL (primeToIdele 𝔫 I) * scalarGL u)) f =
      rightTranslate (scalarGL (unitEmbedding (𝓞 F) F α⁻¹))
        (rightTranslate (scalarGL (primeToIdele 𝔫 I) * scalarGL u) f) := by
    ext z' g'; simp [rightTranslate, mul_assoc]
  rw [hcomp, h1, map_smul, rightTranslate_scalarGL_eq_self_of_isTotallyPositive hf_mod hpos_inv]

/-- Smoothness of `localSubrep 𝔭 f`: every vector `v ∈ localSubrep 𝔭 f` is fixed under right
translation by `localPrincipalCong 𝔭 m` for some `m ≥ 1`. -/
theorem exists_localPrincipalCong_fixed {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    {v : AdelicFn F} (hv : v ∈ localSubrep 𝔭 f) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ u ∈ localPrincipalCong 𝔭 m,
      rightTranslate (singlePlaceGL 𝔭 u) v = v := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, rfl⟩
    have hK1_open : IsOpen (localK1 𝔫 𝔭 : Set (GL (Fin 2) (New.LocField 𝔭))) :=
      (isOpen_level1 F (ne_zero_ideal0 𝔫)).preimage
        (singlePlaceGL_eq_ofAdicCompletionGL 𝔭 ▸ continuous_ofAdicCompletionGL 𝔭)
    let U : Subgroup (GL (Fin 2) (New.LocField 𝔭)) := (localK1 𝔫 𝔭).map (MulAut.conj g).toMonoidHom
    have hU_open : IsOpen (U : Set (GL (Fin 2) (New.LocField 𝔭))) := by
      rw [Subgroup.coe_map]
      convert (Homeomorph.mulRight g⁻¹).isOpenMap _ ((Homeomorph.mulLeft g).isOpenMap _ hK1_open) using 1
      ext x; simp only [Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨g * y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩
    obtain ⟨m, hm1, hmU⟩ := exists_localPrincipalCong_subset_of_isOpen hU_open U.one_mem
    refine ⟨m, hm1, fun u hu ↦ ?_⟩
    rcases hmU hu with ⟨k₁, hk₁, hk₁_eq⟩
    have hmul : u * g = g * k₁ := by have : g * k₁ * g⁻¹ = u := hk₁_eq; rw [← this]; group
    ext z x; change f z (x * singlePlaceGL 𝔭 u * singlePlaceGL 𝔭 g) = f z (x * singlePlaceGL 𝔭 g)
    rw [mul_assoc x, ← map_mul, hmul, map_mul, ← mul_assoc]
    exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hk₁ z (x * singlePlaceGL 𝔭 g)
  | zero => exact ⟨1, le_rfl, fun _ _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨m₁, hm₁, hfix₁⟩; rcases hy with ⟨m₂, hm₂, hfix₂⟩
    refine ⟨max m₁ m₂, le_trans hm₁ (le_max_left _ _), fun u hu ↦ ?_⟩
    rw [map_add, hfix₁ u (localPrincipalCong_antitone 𝔭 (le_max_left _ _) hu),
      hfix₂ u (localPrincipalCong_antitone 𝔭 (le_max_right _ _) hu)]
  | smul c x _ hx =>
    rcases hx with ⟨m, hm, hfix⟩
    exact ⟨m, hm, fun u hu ↦ by rw [map_smul, hfix u hu]⟩

end TotallyReal

end Lib.HilbertModularForms
