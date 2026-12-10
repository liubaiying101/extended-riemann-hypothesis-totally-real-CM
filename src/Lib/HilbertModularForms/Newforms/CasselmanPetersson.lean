module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertModularForms.Petersson.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `GL₂(F_𝔭)`-invariant Petersson inner product on `localSubrep 𝔭 f`

Normalizes `peterssonInnerLevel` across principal congruence levels `K₁(𝔫) ∩ K(𝔭^m)` to obtain
a positive-definite, conjugate-symmetric, `GL₂(F_𝔭)`-invariant Hermitian form on `localSubrep 𝔭 f`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def levelU (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := K1 𝔫 ⊓ principalLevel F (Fin 2) (𝔭.asIdeal ^ m)

omit [NumberField.IsTotallyReal F] in private lemma isOpen_levelU (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : IsOpen (levelU 𝔫 𝔭 m : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
  (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).inter (isOpen_principalLevel F (Fin 2) (pow_ne_zero m 𝔭.ne_bot))

omit [NumberField.IsTotallyReal F] in private lemma isCompact_levelU (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : IsCompact (levelU 𝔫 𝔭 m : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
  (isCompact_level1 F 𝔫.1).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_levelU 𝔫 𝔭 m)) inf_le_left

omit [NumberField.IsTotallyReal F] in private lemma finite_quotient_of_le {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) : Finite (U₂ ⧸ U₁.subgroupOf U₂) := by
  have := isCompact_iff_compactSpace.mp hcpt₂
  have : DiscreteTopology (U₂ ⧸ U₁.subgroupOf U₂) := QuotientGroup.discreteTopology (hopen₁.preimage continuous_subtypeVal)
  exact Set.finite_univ_iff.mp <| by simpa [Set.image_univ, QuotientGroup.mk_surjective.range_eq] using (isCompact_univ.image QuotientGroup.continuous_mk).finite_of_discrete

omit [NumberField.IsTotallyReal F] in private lemma relIndex_centerIn_pos_of_le {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) : 0 < (centerIn (F := F) U₁).relIndex (centerIn U₂) := by
  have := finite_quotient_of_le hopen₁ hcpt₂
  let φ : centerIn (F := F) U₂ ⧸ (centerIn U₁).subgroupOf (centerIn U₂) → U₂ ⧸ U₁.subgroupOf U₂ :=
    Quotient.map' (fun x ↦ ⟨diagEmb x.1, x.2.2⟩) fun x y h ↦ by rw [QuotientGroup.leftRel_apply] at h ⊢; simpa [Subgroup.mem_subgroupOf, map_mul, map_inv] using h.2
  have hinj : Function.Injective φ := Quotient.ind₂ fun x y h ↦ by
    change QuotientGroup.mk (s := U₁.subgroupOf U₂) ⟨diagEmb x.1, x.2.2⟩ = QuotientGroup.mk (s := U₁.subgroupOf U₂) ⟨diagEmb y.1, y.2.2⟩ at h
    rw [QuotientGroup.eq] at h ⊢; exact ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ x.2.1) y.2.1, by simpa [Subgroup.mem_subgroupOf, map_mul, map_inv] using h⟩
  have := Finite.of_injective φ hinj; exact Nat.card_pos

omit [NumberField.IsTotallyReal F] in private lemma centerIn_conj (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : centerIn (F := F) (U.map (MulAut.conj h).toMonoidHom) = centerIn U := by
  ext γ; simp only [centerIn, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine and_congr_right fun hzc ↦ ?_; obtain ⟨a, rfl⟩ := mem_center_GL2_isScalar hzc
  have hcomm : ∀ x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], x * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * x⁻¹ = diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := fun x ↦ by
    have hx : x * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * x := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [hx, mul_inv_cancel_right]
  exact ⟨fun ⟨v, hv, hvh⟩ ↦ by rwa [show v = h⁻¹ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * h by rw [← hvh]; group,
    show h⁻¹ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * h = _ from by simpa using hcomm h⁻¹] at hv, fun hu ↦ ⟨_, hu, hcomm h⟩⟩

private lemma rightTranslate_mem_CuspForms_conj {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {f : AdelicFn F} (hf : f ∈ CuspForms k U) : rightTranslate h₀ f ∈ CuspForms k (U.map (MulAut.conj h₀).toMonoidHom) := by
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * h₀),
    mem_invariantSubmodule_iff.mpr fun u' hu' z g ↦ ?_⟩, fun g ↦ hf.1.1.2 (g * h₀)⟩, fun g ↦ hf.1.2 (g * h₀)⟩, fun g ↦ hf.2 (g * h₀)⟩
  obtain ⟨u, hu, rfl⟩ := hu'; simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [show g * (h₀ * u * h₀⁻¹) * h₀ = (g * h₀) * u by group]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z (g * h₀)

omit [NumberField.IsTotallyReal F] in private lemma singlePlaceGL_comm_of_evalAt_eq_one {𝔭 : HeightOneSpectrum (𝓞 F)} (g : GL (Fin 2) (New.LocField 𝔭)) {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hh : Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) h = 1) : singlePlaceGL 𝔭 g * h = h * singlePlaceGL 𝔭 g := by
  apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  by_cases hv : v = 𝔭
  · subst hv; have hp : ∀ a b : Fin 2, (h.1 a b) v = if a = b then 1 else 0 := fun a b ↦ by
      simpa [Matrix.GeneralLinearGroup.map_apply, New.evalAt_apply, Matrix.one_apply] using congrArg (fun M : GL (Fin 2) (New.LocField v) ↦ M.1 a b) hh
    fin_cases i <;> fin_cases j <;> simp [hp]
  · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 g _ _ hv]

omit [NumberField.IsTotallyReal F] in private lemma map_evalAt_mem_localPrincipalCong {𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ} {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hk : k ∈ principalLevel F (Fin 2) (𝔭.asIdeal ^ m)) : Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) k ∈ localPrincipalCong 𝔭 m := by
  obtain ⟨hk_int, hkinv_int, hcong⟩ := mem_principalLevel_iff.mp hk; rw [mem_localPrincipalCong_iff]
  refine ⟨fun i j ↦ mem_integralAdeles.mp (hk_int i j) 𝔭, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [← map_inv (Matrix.GeneralLinearGroup.map (New.evalAt 𝔭)) k]; exact mem_integralAdeles.mp (hkinv_int i j) 𝔭
  · have h1 : ((1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) i j : 𝔸ᶠ[𝓞 F, F]) 𝔭 = (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j := by
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    simpa [Matrix.GeneralLinearGroup.map_apply, New.evalAt_apply, h1] using valued_le_of_mem_completedIdeal (v := 𝔭) (k := m) le_rfl (hcong i j)

omit [NumberField.IsTotallyReal F] in private lemma map_evalAt_mul_inv_singlePlaceGL {𝔭 : HeightOneSpectrum (𝓞 F)} (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) (g * (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) g))⁻¹) = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j; rw [map_mul, map_inv]
  have hsp : Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) g)) = Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) g := by
    apply Units.ext; apply Matrix.ext; intro a b; simp [Matrix.GeneralLinearGroup.map_apply, New.evalAt_apply, singlePlaceGL_apply_self]
  rw [hsp, mul_inv_cancel]

private lemma mem_CuspForms_levelU {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) {u : AdelicFn F} (hu : u ∈ localSubrep 𝔭 f) {m : ℕ}
    (hm : localPrincipalCong 𝔭 m ≤ localK1 𝔫 𝔭) (hfix : ∀ x ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 x) u = u) :
    u ∈ CuspForms k (levelU 𝔫 𝔭 m) := by
  have hbot : ∀ w ∈ localSubrep 𝔭 f, w ∈ CuspForms k ⊥ := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨g, rfl⟩; have h := rightTranslate_mem_CuspForms_conj (singlePlaceGL 𝔭 g) hf; exact ⟨ModularForms_antitone k bot_le h.1, h.2⟩
    | zero => exact Submodule.zero_mem _ | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy | smul c _ _ hx => exact Submodule.smul_mem _ c hx
  have haway : ∀ w ∈ localSubrep 𝔭 f, ∀ {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, h ∈ K1 𝔫 → Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) h = 1 → rightTranslate h w = w := fun w hw h hh hhp ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨g, rfl⟩; ext z x; change f z (x * h * singlePlaceGL 𝔭 g) = f z (x * singlePlaceGL 𝔭 g)
                  rw [mul_assoc x h _, ← singlePlaceGL_comm_of_evalAt_eq_one g hhp, ← mul_assoc x _ h]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 h hh z (x * singlePlaceGL 𝔭 g)
    | zero => simp | add _ _ _ _ hx hy => rw [map_add, hx, hy] | smul c _ _ hx => rw [map_smul, hx]
  refine ⟨⟨⟨⟨(hbot u hu).1.1.1.1, mem_invariantSubmodule_iff.mpr fun g hg z x ↦ ?_⟩, (hbot u hu).1.1.2⟩, (hbot u hu).1.2⟩, (hbot u hu).2⟩
  let g_loc := Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) g; have hg_loc := map_evalAt_mem_localPrincipalCong (m := m) hg.2
  have hrt : rightTranslate g u = u := by
    rw [show g = g * (singlePlaceGL 𝔭 g_loc)⁻¹ * singlePlaceGL 𝔭 g_loc by simp,
      show rightTranslate (g * (singlePlaceGL 𝔭 g_loc)⁻¹ * singlePlaceGL 𝔭 g_loc) u = rightTranslate (g * (singlePlaceGL 𝔭 g_loc)⁻¹) (rightTranslate (singlePlaceGL 𝔭 g_loc) u) from by ext z' x'; simp [rightTranslate, mul_assoc],
      hfix g_loc hg_loc, haway u hu (mul_mem hg.1 (inv_mem (hm hg_loc))) (map_evalAt_mul_inv_singlePlaceGL g)]
  exact congrFun (congrFun hrt z) x

private def localNormFactor (𝔫 : (Ideal (𝓞 F))⁰) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : ℂ :=
  (U.relIndex (K1 𝔫) : ℂ)⁻¹ * ((centerIn (F := F) U).relIndex (centerIn (K1 𝔫)) : ℂ)

private lemma localNormFactor_mul_petersson_mono {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {a b : ℕ} (hab : a ≤ b) {u v : AdelicFn F} (hu : u ∈ CuspForms k (levelU 𝔫 𝔭 a)) (hv : v ∈ CuspForms k (levelU 𝔫 𝔭 a)) :
    localNormFactor 𝔫 (levelU 𝔫 𝔭 b) * peterssonInnerLevel k (levelU 𝔫 𝔭 b) u v = localNormFactor 𝔫 (levelU 𝔫 𝔭 a) * peterssonInnerLevel k (levelU 𝔫 𝔭 a) u v := by
  let Ua := levelU 𝔫 𝔭 a; let Ub := levelU 𝔫 𝔭 b
  have hle : Ub ≤ Ua := inf_le_inf_left _ (principalLevel_mono F (Fin 2) (Ideal.pow_le_pow_right hab))
  have hU := Subgroup.relIndex_mul_relIndex Ub Ua (K1 𝔫) hle inf_le_left
  have hZ := Subgroup.relIndex_mul_relIndex (centerIn (F := F) Ub) (centerIn Ua) (centerIn (K1 𝔫)) (fun _ h ↦ ⟨h.1, hle h.2⟩) (fun _ h ↦ ⟨h.1, (inf_le_left : Ua ≤ K1 𝔫) h.2⟩)
  have := finite_quotient_of_le (isOpen_levelU 𝔫 𝔭 b) (isCompact_levelU 𝔫 𝔭 a)
  have hUab_ne : (Ub.relIndex Ua : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsub := peterssonInnerLevel_le_subgroup hle (isOpen_levelU 𝔫 𝔭 b) (isCompact_levelU 𝔫 𝔭 a) hu hv
  have hZ' : ((centerIn (F := F) Ub).relIndex (centerIn (K1 𝔫)) : ℂ) = ((centerIn Ua).relIndex (centerIn (K1 𝔫)) : ℂ) * ((centerIn Ub).relIndex (centerIn Ua) : ℂ) := by rw [← Nat.cast_mul, mul_comm, hZ]
  have hU' : (Ub.relIndex (K1 𝔫) : ℂ) = (Ub.relIndex Ua : ℂ) * (Ua.relIndex (K1 𝔫) : ℂ) := by rw [← Nat.cast_mul, hU]
  simp only [localNormFactor]; rw [hU', mul_inv, hZ']
  calc (Ub.relIndex Ua : ℂ)⁻¹ * (Ua.relIndex (K1 𝔫) : ℂ)⁻¹ * (((centerIn Ua).relIndex (centerIn (K1 𝔫)) : ℂ) * ((centerIn Ub).relIndex (centerIn Ua) : ℂ)) * peterssonInnerLevel k Ub u v
      = (Ua.relIndex (K1 𝔫) : ℂ)⁻¹ * ((centerIn Ua).relIndex (centerIn (K1 𝔫)) : ℂ) * ((Ub.relIndex Ua : ℂ)⁻¹ * (((centerIn Ub).relIndex (centerIn Ua) : ℂ) * peterssonInnerLevel k Ub u v)) := by ring
    _ = (Ua.relIndex (K1 𝔫) : ℂ)⁻¹ * ((centerIn Ua).relIndex (centerIn (K1 𝔫)) : ℂ) * ((Ub.relIndex Ua : ℂ)⁻¹ * ((Ub.relIndex Ua : ℂ) * peterssonInnerLevel k Ua u v)) := by rw [hsub]
    _ = (Ua.relIndex (K1 𝔫) : ℂ)⁻¹ * ((centerIn Ua).relIndex (centerIn (K1 𝔫)) : ℂ) * peterssonInnerLevel k Ua u v := by rw [← mul_assoc _ (Ub.relIndex Ua : ℂ), inv_mul_cancel₀ hUab_ne, one_mul]

private def GL2LocInt (𝔭 : HeightOneSpectrum (𝓞 F)) : Subgroup (GL (Fin 2) (New.LocField 𝔭)) where
  carrier := {g | (∀ i j, g.1 i j ∈ New.LocInt 𝔭) ∧ (∀ i j, g⁻¹.1 i j ∈ New.LocInt 𝔭)}
  one_mem' := ⟨fun i j ↦ by by_cases hij : i = j <;> simp [hij, one_mem, zero_mem], fun i j ↦ by by_cases hij : i = j <;> simp [hij, one_mem, zero_mem]⟩
  mul_mem' {a b} ha hb := ⟨fun i j ↦ by simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; exact add_mem (mul_mem (ha.1 i 0) (hb.1 0 j)) (mul_mem (ha.1 i 1) (hb.1 1 j)),
    fun i j ↦ by simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; exact add_mem (mul_mem (hb.2 i 0) (ha.2 0 j)) (mul_mem (hb.2 i 1) (ha.2 1 j))⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

omit [NumberField.IsTotallyReal F] in private lemma singlePlaceGL_normalizes_levelU
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    (hm : localPrincipalCong 𝔭 m ≤ localK1 𝔫 𝔭) {k : GL (Fin 2) (New.LocField 𝔭)} (hk : k ∈ GL2LocInt 𝔭) :
    (levelU 𝔫 𝔭 m).map (MulAut.conj (singlePlaceGL 𝔭 k)).toMonoidHom = levelU 𝔫 𝔭 m := by
  have hconj_loc : ∀ {k₀ u₀ : GL (Fin 2) (New.LocField 𝔭)}, k₀ ∈ GL2LocInt 𝔭 → u₀ ∈ localPrincipalCong 𝔭 m → k₀ * u₀ * k₀⁻¹ ∈ localPrincipalCong 𝔭 m := by
    intro k₀ u₀ hk₀ hu₀; have hu' := mem_localPrincipalCong_iff.mp hu₀
    have hprod := (GL2LocInt 𝔭).mul_mem ((GL2LocInt 𝔭).mul_mem hk₀ ⟨hu'.1, hu'.2.1⟩) ((GL2LocInt 𝔭).inv_mem hk₀)
    refine mem_localPrincipalCong_iff.mpr ⟨hprod.1, hprod.2, fun i j ↦ ?_⟩
    have hkk : k₀.1 * k₀⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hsub : ((k₀ * u₀ * k₀⁻¹ : GL (Fin 2) (New.LocField 𝔭)).1 - 1) = k₀.1 * (u₀.1 - 1) * k₀⁻¹.1 := by simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hkk]
    change Valued.v (((k₀ * u₀ * k₀⁻¹ : GL (Fin 2) (New.LocField 𝔭)).1 - 1) i j) ≤ WithZero.exp (-(m : ℤ))
    rw [hsub, Matrix.mul_apply, Fin.sum_univ_two]
    refine (Valued.v.map_add _ _).trans (max_le ?_ ?_) <;> · rw [Matrix.mul_apply, Fin.sum_univ_two, add_mul]; refine (Valued.v.map_add _ _).trans (max_le ?_ ?_) <;> · rw [map_mul, map_mul]; exact (mul_le_mul' (mul_le_mul' (hk₀.1 _ _) (hu'.2.2 _ _)) (hk₀.2 _ _)).trans_eq (by simp)
  have hconj : ∀ {k₀ : GL (Fin 2) (New.LocField 𝔭)}, k₀ ∈ GL2LocInt 𝔭 → ∀ {u}, u ∈ levelU 𝔫 𝔭 m → singlePlaceGL 𝔭 k₀ * u * (singlePlaceGL 𝔭 k₀)⁻¹ ∈ levelU 𝔫 𝔭 m := by
    intro k₀ hk₀ u hu; let u_loc := Matrix.GeneralLinearGroup.map (New.evalAt 𝔭) u
    have hu_loc := map_evalAt_mem_localPrincipalCong (m := m) hu.2; let u_away := u * (singlePlaceGL 𝔭 u_loc)⁻¹
    have hu_away := (levelU 𝔫 𝔭 m).mul_mem hu ((levelU 𝔫 𝔭 m).inv_mem ⟨hm hu_loc, hu_loc⟩)
    have hcomm := singlePlaceGL_comm_of_evalAt_eq_one k₀ (map_evalAt_mul_inv_singlePlaceGL u)
    rw [show singlePlaceGL 𝔭 k₀ * u * (singlePlaceGL 𝔭 k₀)⁻¹ = u_away * singlePlaceGL 𝔭 (k₀ * u_loc * k₀⁻¹) by rw [show u = u_away * singlePlaceGL 𝔭 u_loc by simp [u_away], ← mul_assoc _ u_away, hcomm, mul_assoc u_away, mul_assoc u_away, ← map_inv, ← map_mul, ← map_mul]]
    have hw := hconj_loc hk₀ hu_loc; exact (levelU 𝔫 𝔭 m).mul_mem hu_away ⟨hm hw, hw⟩
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hconj hk hu, fun hx ↦ ⟨(singlePlaceGL 𝔭 k)⁻¹ * x * singlePlaceGL 𝔭 k, by simpa [map_inv] using hconj ((GL2LocInt 𝔭).inv_mem hk) hx, by group⟩⟩

omit [NumberField.IsTotallyReal F] in private lemma singlePlaceGL_scalar_mem_center (𝔭 : HeightOneSpectrum (𝓞 F)) (z : (New.LocField 𝔭)ˣ) : singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) z) ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
  rw [Subgroup.mem_center_iff]; intro y; apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  by_cases hv : v = 𝔭
  · subst hv; fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_self, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 _ _ _ hv]

private def wMat (K : Type*) [Field K] : GL (Fin 2) K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma matrix_fin2_mul {R : Type*} [NonUnitalNonAssocSemiring R] (a b c d e f g h : R) : !![a, b; c, d] * !![e, f; g, h] = !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagGL_coe_fin2 {R : Type*} [CommRing R] (a b : Rˣ) : (TauCeti.diagGL ![a, b]).1 = !![(a : R), 0; 0, (b : R)] := by ext i j; rw [TauCeti.diagGL_apply]; fin_cases i <;> fin_cases j <;> rfl
private lemma upperRight_coe_fin2 {R : Type*} [CommRing R] (x : R) : (Matrix.GeneralLinearGroup.upperRightHom x).1 = !![1, x; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl

omit [NumberField.IsTotallyReal F] in private lemma wMat_mem_GL2LocInt (𝔭 : HeightOneSpectrum (𝓞 F)) : wMat (New.LocField 𝔭) ∈ GL2LocInt 𝔭 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [wMat, zero_mem, one_mem], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [wMat, zero_mem, one_mem]⟩

omit [NumberField.IsTotallyReal F] in private lemma bruhat_decomp {K : Type*} [Field K] (g : GL (Fin 2) K) : (∃ a c : Kˣ, ∃ x : K, g = TauCeti.diagGL ![a, c] * Matrix.GeneralLinearGroup.upperRightHom x) ∨ (∃ a c : Kˣ, ∃ b x : K, g = TauCeti.diagGL ![a, c] * Matrix.GeneralLinearGroup.upperRightHom b * (wMat K * Matrix.GeneralLinearGroup.upperRightHom x)) := by
  by_cases hc : g.1 1 0 = 0
  · have hdet : g.1 0 0 * g.1 1 1 ≠ 0 := by have hd := g.det.ne_zero; rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    let a := Units.mk0 (g.1 0 0) (left_ne_zero_of_mul hdet); let c := Units.mk0 (g.1 1 1) (right_ne_zero_of_mul hdet)
    refine Or.inl ⟨a, c, a.1⁻¹ * g.1 0 1, Units.ext ?_⟩
    rw [Units.val_mul, diagGL_coe_fin2, upperRight_coe_fin2, matrix_fin2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, c, hc, mul_inv_cancel_left₀ (left_ne_zero_of_mul hdet)]
  · let c := Units.mk0 (g.1 1 0) hc; let detg := g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0
    have hdet : detg ≠ 0 := by have hd := g.det.ne_zero; rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hd
    have hdet1 : g.1 0 1 * g.1 1 0 - g.1 0 0 * g.1 1 1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hdet
    let a := Units.mk0 (-detg * c.1⁻¹) (mul_ne_zero (neg_ne_zero.mpr hdet) (inv_ne_zero c.ne_zero))
    refine Or.inr ⟨a, c, a.1⁻¹ * g.1 0 0, c.1⁻¹ * g.1 1 1, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, diagGL_coe_fin2, upperRight_coe_fin2, upperRight_coe_fin2,
      show (wMat K).1 = !![0, 1; 1, 0] from rfl, matrix_fin2_mul, matrix_fin2_mul, matrix_fin2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, c, detg] <;> field_simp [hc, hdet1]; ring

omit [NumberField.IsTotallyReal F] in private lemma GL2_generated_by_GL2LocInt_scalar_diag
    (𝔭 : HeightOneSpectrum (𝓞 F)) (H : Subgroup (GL (Fin 2) (New.LocField 𝔭))) (hK : GL2LocInt 𝔭 ≤ H)
    (hZ : Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer 𝔭) ∈ H)
    (hD : TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)] ∈ H) : H = ⊤ := by
  let ϖ := New.uniformizer 𝔭; let d := TauCeti.diagGL ![ϖ, (1 : (New.LocField 𝔭)ˣ)]
  have hdiag_mem : ∀ a c : (New.LocField 𝔭)ˣ, TauCeti.diagGL ![a, c] ∈ H := fun a c ↦ by
    have hsplit : ∀ x : (New.LocField 𝔭)ˣ, ∃ u : (New.LocField 𝔭)ˣ, ∃ n : ℤ, Valued.v (u : New.LocField 𝔭) = 1 ∧ x = u * ϖ ^ n := fun x ↦ by
      let n : ℤ := - WithZero.log (Valued.v (x : New.LocField 𝔭)); refine ⟨x * ϖ⁻¹ ^ n, n, ?_, by simp⟩
      have hne : Valued.v (x : New.LocField 𝔭) ≠ 0 := by simp
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, map_mul, map_zpow₀, map_inv₀,
        New.v_uniformizer, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one, ← WithZero.exp_log hne, ← WithZero.exp_add]; simp [n]
    obtain ⟨u₁, n₁, hu₁, rfl⟩ := hsplit a; obtain ⟨u₂, n₂, hu₂, rfl⟩ := hsplit c
    have hinv_d : (TauCeti.diagGL ![u₁, u₂])⁻¹ = TauCeti.diagGL ![u₁⁻¹, u₂⁻¹] := by rw [← map_inv]; congr 1; ext i; fin_cases i <;> rfl
    have hu_mem : TauCeti.diagGL ![u₁, u₂] ∈ H := hK ⟨fun i j ↦ by
        rw [diagGL_coe_fin2]; fin_cases i <;> fin_cases j <;> simp [zero_mem]; exacts [hu₁.le, hu₂.le],
      fun i j ↦ by
        rw [hinv_d, diagGL_coe_fin2]; fin_cases i <;> fin_cases j <;> simp [zero_mem]
        · exact show Valued.v (u₁ : New.LocField 𝔭)⁻¹ ≤ 1 by rw [map_inv₀, hu₁, inv_one]
        · exact show Valued.v (u₂ : New.LocField 𝔭)⁻¹ ≤ 1 by rw [map_inv₀, hu₂, inv_one]⟩
    have hsc : Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ = TauCeti.diagGL ![ϖ, ϖ] := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar]
    have hpow : TauCeti.diagGL ![u₁ * ϖ ^ n₁, u₂ * ϖ ^ n₂] = TauCeti.diagGL ![u₁, u₂] * (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ) ^ n₂ * d ^ (n₁ - n₂) := by
      rw [hsc, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul]; congr 1; ext i; fin_cases i <;> simp [mul_assoc, ← zpow_add, add_sub_cancel]
    rw [hpow]; exact H.mul_mem (H.mul_mem hu_mem (H.zpow_mem hZ n₂)) (H.zpow_mem hD (n₁ - n₂))
  have hur_mem : ∀ b : New.LocField 𝔭, Matrix.GeneralLinearGroup.upperRightHom b ∈ H := fun b ↦ by
    let n : ℕ := (WithZero.log (Valued.v b)).toNat
    have hb₀ : (ϖ : New.LocField 𝔭) ^ n * b ∈ New.LocInt 𝔭 := by
      by_cases hb : b = 0; · simp [hb, zero_mem]
      · change Valued.v ((ϖ : New.LocField 𝔭) ^ n * b) ≤ 1; have hvb : Valued.v b ≠ 0 := by simp [hb]
        rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_log hvb, ← WithZero.exp_add, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
    have hconj : ∀ (m : ℕ) (x : New.LocField 𝔭), d⁻¹ ^ m * Matrix.GeneralLinearGroup.upperRightHom ((ϖ : New.LocField 𝔭) ^ m * x) * d ^ m = Matrix.GeneralLinearGroup.upperRightHom x := fun m x ↦ by
      have hdinv : d⁻¹ = TauCeti.diagGL ![ϖ⁻¹, (1 : (New.LocField 𝔭)ˣ)] := by rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp
      have h1 : ∀ y : New.LocField 𝔭, d⁻¹ * Matrix.GeneralLinearGroup.upperRightHom ((ϖ : New.LocField 𝔭) * y) * d = Matrix.GeneralLinearGroup.upperRightHom y := fun y ↦ Units.ext <| by
        rw [Units.val_mul, Units.val_mul, hdinv, diagGL_coe_fin2, diagGL_coe_fin2, upperRight_coe_fin2, matrix_fin2_mul, matrix_fin2_mul]
        simp [Units.val_inv_eq_inv_val]
      induction m with | zero => simp | succ k ih =>
        calc d⁻¹ ^ (k + 1) * Matrix.GeneralLinearGroup.upperRightHom ((ϖ : New.LocField 𝔭) ^ (k + 1) * x) * d ^ (k + 1)
            = d⁻¹ ^ k * (d⁻¹ * Matrix.GeneralLinearGroup.upperRightHom ((ϖ : New.LocField 𝔭) * ((ϖ : New.LocField 𝔭) ^ k * x)) * d) * d ^ k := by
              rw [pow_succ (d⁻¹) k, pow_succ' d k, show (ϖ : New.LocField 𝔭) ^ (k + 1) * x = (ϖ : New.LocField 𝔭) * ((ϖ : New.LocField 𝔭) ^ k * x) by ring]; group
          _ = Matrix.GeneralLinearGroup.upperRightHom x := by rw [h1, ih]
    have hinv : (Matrix.GeneralLinearGroup.upperRightHom ((ϖ : New.LocField 𝔭) ^ n * b))⁻¹ = Matrix.GeneralLinearGroup.upperRightHom (-((ϖ : New.LocField 𝔭) ^ n * b)) := by
      symm; apply eq_inv_of_mul_eq_one_left; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : Matrix.GeneralLinearGroup.upperRightHom ((ϖ : New.LocField 𝔭) ^ n * b) ∈ H :=
      hK ⟨fun i j ↦ by rw [upperRight_coe_fin2]; fin_cases i <;> fin_cases j <;> simp [hb₀, one_mem, zero_mem],
          fun i j ↦ by rw [hinv, upperRight_coe_fin2]; fin_cases i <;> fin_cases j <;> simp [neg_mem hb₀, one_mem, zero_mem]⟩
    rw [← hconj n b]; exact H.mul_mem (H.mul_mem (H.pow_mem (H.inv_mem hD) n) h0) (H.pow_mem hD n)
  rw [eq_top_iff]; intro g _; rcases bruhat_decomp g with ⟨a, c, x, rfl⟩ | ⟨a, c, b, x, rfl⟩
  · exact H.mul_mem (hdiag_mem a c) (hur_mem x)
  · exact H.mul_mem (H.mul_mem (hdiag_mem a c) (hur_mem b)) (H.mul_mem (hK (wMat_mem_GL2LocInt 𝔭)) (hur_mem x))

private lemma petersson_diag_unif_inv {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {m : ℕ} (hm : localPrincipalCong 𝔭 m ≤ localK1 𝔫 𝔭) {u v : AdelicFn F}
    (hu : u ∈ CuspForms k (levelU 𝔫 𝔭 m)) (hv : v ∈ CuspForms k (levelU 𝔫 𝔭 m))
    (hu' : rightTranslate (singlePlaceGL 𝔭 (TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)])) u ∈ CuspForms k (levelU 𝔫 𝔭 m))
    (hv' : rightTranslate (singlePlaceGL 𝔭 (TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)])) v ∈ CuspForms k (levelU 𝔫 𝔭 m)) :
    peterssonInnerLevel k (levelU 𝔫 𝔭 m) (rightTranslate (singlePlaceGL 𝔭 (TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)])) u)
        (rightTranslate (singlePlaceGL 𝔭 (TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)])) v) = peterssonInnerLevel k (levelU 𝔫 𝔭 m) u v := by
  let d := TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)]; let h_d := singlePlaceGL 𝔭 d
  let U := levelU 𝔫 𝔭 m; let U' := U.map (MulAut.conj h_d).toMonoidHom; let W := U ⊓ U'
  have hU_open := isOpen_levelU 𝔫 𝔭 m; have hU_cpt := isCompact_levelU 𝔫 𝔭 m
  have hU'_open : IsOpen (U' : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    have hhome : IsOpen (((Homeomorph.mulLeft h_d).trans (Homeomorph.mulRight h_d⁻¹)) '' (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) :=
      ((Homeomorph.mulLeft h_d).trans (Homeomorph.mulRight h_d⁻¹)).isOpenMap _ hU_open
    rw [Subgroup.coe_map]; exact (show ((MulAut.conj h_d).toMonoidHom '' (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) =
      ((Homeomorph.mulLeft h_d).trans (Homeomorph.mulRight h_d⁻¹)) '' (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) from rfl) ▸ hhome
  have hU'_cpt : IsCompact (U' : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by rw [Subgroup.coe_map]; exact hU_cpt.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hW_open : IsOpen (W : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := hU_open.inter hU'_open
  have hsub₁ := peterssonInnerLevel_le_subgroup (inf_le_left : W ≤ U) hW_open hU_cpt hu' hv'
  have hsub₂ := peterssonInnerLevel_le_subgroup (inf_le_right : W ≤ U') hW_open hU'_cpt (rightTranslate_mem_CuspForms_conj h_d hu) (rightTranslate_mem_CuspForms_conj h_d hv)
  have hrt := peterssonInnerLevel_rightTranslate hU_open hU_cpt h_d hu hv
  have hW_idx : W.relIndex U = W.relIndex U' := by
    let h_w := singlePlaceGL 𝔭 (wMat (New.LocField 𝔭)); let x := h_d * h_w
    have hw_norm := singlePlaceGL_normalizes_levelU (k := wMat (New.LocField 𝔭)) hm (wMat_mem_GL2LocInt 𝔭)
    have hxU : U.map (MulAut.conj x).toMonoidHom = U' := by rw [show (MulAut.conj x).toMonoidHom = (MulAut.conj h_d).toMonoidHom.comp (MulAut.conj h_w).toMonoidHom from by ext y; simp [x, mul_assoc], ← Subgroup.map_map, hw_norm]
    have hxU' : U'.map (MulAut.conj x).toMonoidHom = U := by
      have hdwd : d * wMat (New.LocField 𝔭) * d = Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer 𝔭) * wMat (New.LocField 𝔭) := by
        apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [d, wMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar]
      have hxhd : x * h_d = singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer 𝔭)) * h_w := by simp only [x, h_d, h_w, ← map_mul, hdwd]
      have hcent := Subgroup.mem_center_iff.mp (singlePlaceGL_scalar_mem_center 𝔭 (New.uniformizer 𝔭))
      have hcomp : ((MulAut.conj x).toMonoidHom).comp (MulAut.conj h_d).toMonoidHom =
          (MulAut.conj (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer 𝔭)))).toMonoidHom.comp (MulAut.conj h_w).toMonoidHom :=
        MonoidHom.ext fun y ↦ by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
                                 rw [show x * (h_d * y * h_d⁻¹) * x⁻¹ = (x * h_d) * y * (x * h_d)⁻¹ by simp [mul_assoc], hxhd]; simp [mul_assoc]
      have hcid : (MulAut.conj (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer 𝔭)))).toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun y ↦ by change singlePlaceGL 𝔭 _ * y * (singlePlaceGL 𝔭 _)⁻¹ = y; rw [← hcent y, mul_inv_cancel_right]
      rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hw_norm, hcid, Subgroup.map_id]
    have hxW : W.map (MulAut.conj x).toMonoidHom = W := by rw [show W = U ⊓ U' from rfl, Subgroup.map_inf _ _ _ (MulAut.conj x).injective, hxU, hxU', inf_comm]
    have hrel := (Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj x).toMonoidHom) W U (MulAut.conj x).injective).symm; rwa [hxW, hxU] at hrel
  have := finite_quotient_of_le (U₁ := W) (U₂ := U) hW_open hU_cpt
  have hWU_ne : (W.relIndex U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [centerIn_conj] at hsub₂; rw [hrt, ← hW_idx] at hsub₂; exact mul_left_cancel₀ hWU_ne (hsub₁.symm.trans hsub₂)

/-- Existence of a `GL₂(F_𝔭)`-invariant positive-definite Hermitian inner product on
`localSubrep 𝔭 f` for any cusp form `f ∈ CuspForms k (K1 𝔫)`. -/
theorem exists_localSubrep_invariant_inner
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) :
    ∃ B : localSubrep 𝔭 f → localSubrep 𝔭 f → ℂ,
      (∀ u v w, B (u + v) w = B u w + B v w) ∧
      (∀ (c : ℂ) u v, B (c • u) v = starRingEnd ℂ c * B u v) ∧
      (∀ u v, B u v = starRingEnd ℂ (B v u)) ∧
      (∀ v, v ≠ 0 → B v v ≠ 0) ∧
      (∀ (g : GL (Fin 2) (New.LocField 𝔭)) (u v : localSubrep 𝔭 f),
        B ⟨rightTranslate (singlePlaceGL 𝔭 g) u.1, rightTranslate_mem_localSubrep 𝔭 f g u.2⟩
          ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1, rightTranslate_mem_localSubrep 𝔭 f g v.2⟩ =
          B u v) := by
  have hsp : singlePlaceGL (F := F) 𝔭 = ofAdicCompletionGL F 𝔭 := by
    refine MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_
    have hmat : ((ofAdicCompletionGL F 𝔭 g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
        FiniteAdeleRing.single F 𝔭 (g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) + (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j := by rw [coe_ofAdicCompletionGL, ofAdicCompletionMatrix_apply]; rfl
    rw [hmat, FiniteAdeleRing.add_apply]; by_cases hv : v = 𝔭
    · rw [hv, singlePlaceGL_apply_self, single_apply_self]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · rw [singlePlaceGL_apply_ne 𝔭 g i j hv, single_apply_of_ne hv, zero_add]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  obtain ⟨m₀, -, hm₀_sub⟩ := exists_localPrincipalCong_subset_of_isOpen
    ((isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).preimage (hsp ▸ continuous_ofAdicCompletionGL 𝔭)) (localK1 𝔫 𝔭).one_mem
  have hm₀_le : localPrincipalCong 𝔭 m₀ ≤ localK1 𝔫 𝔭 := hm₀_sub
  let fixM (u : localSubrep 𝔭 f) : ℕ := max m₀ (exists_localPrincipalCong_fixed 𝔭 hf u.2).choose
  have hfix_le : ∀ (u : localSubrep 𝔭 f) {m}, fixM u ≤ m → ∀ x ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 x) u.1 = u.1 :=
    fun u _ hm x hx ↦ (exists_localPrincipalCong_fixed 𝔭 hf u.2).choose_spec.2 x (localPrincipalCong_antitone 𝔭 ((le_max_right _ _).trans hm) hx)
  have hm₀_fix : ∀ (u : localSubrep 𝔭 f) {m}, fixM u ≤ m → localPrincipalCong 𝔭 m ≤ localK1 𝔫 𝔭 := fun _ _ hm ↦ (localPrincipalCong_antitone 𝔭 ((le_max_left _ _).trans hm)).trans hm₀_le
  have hCusp_le : ∀ (u : localSubrep 𝔭 f) {m}, fixM u ≤ m → u.1 ∈ CuspForms k (levelU 𝔫 𝔭 m) := fun u _ hm ↦ mem_CuspForms_levelU hf u.2 (hm₀_fix u hm) (hfix_le u hm)
  let B : localSubrep 𝔭 f → localSubrep 𝔭 f → ℂ := fun u v ↦ let m := max (fixM u) (fixM v); localNormFactor 𝔫 (levelU 𝔫 𝔭 m) * peterssonInnerLevel k (levelU 𝔫 𝔭 m) u.1 v.1
  have hB_eq : ∀ {m : ℕ} {u v : localSubrep 𝔭 f}, m₀ ≤ m → (∀ x ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 x) u.1 = u.1) →
      (∀ x ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 x) v.1 = v.1) → B u v = localNormFactor 𝔫 (levelU 𝔫 𝔭 m) * peterssonInnerLevel k (levelU 𝔫 𝔭 m) u.1 v.1 := by
    intro m u v hm hu hv; let m₁ := max (fixM u) (fixM v); have hm_le := (localPrincipalCong_antitone 𝔭 hm).trans hm₀_le
    change localNormFactor 𝔫 (levelU 𝔫 𝔭 m₁) * peterssonInnerLevel k (levelU 𝔫 𝔭 m₁) u.1 v.1 = _
    rw [← localNormFactor_mul_petersson_mono (le_max_right _ m₁) (hCusp_le u (le_max_left _ _)) (hCusp_le v (le_max_right _ _)),
      localNormFactor_mul_petersson_mono (le_max_left _ m₁) (mem_CuspForms_levelU hf u.2 hm_le hu) (mem_CuspForms_levelU hf v.2 hm_le hv)]
  have hadd : ∀ u v w : localSubrep 𝔭 f, B (u + v) w = B u w + B v w := fun u v w ↦ by
    let m := max (max (fixM u) (fixM v)) (fixM w); have hm₀m : m₀ ≤ m := (le_max_left _ _).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    have hfuv : ∀ x ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 x) (u + v).1 = (u + v).1 := fun x hx ↦ by
      change rightTranslate (singlePlaceGL 𝔭 x) (u.1 + v.1) = u.1 + v.1; rw [map_add, hfix_le u (le_trans (le_max_left _ _) (le_max_left _ _)) x hx, hfix_le v (le_trans (le_max_right _ _) (le_max_left _ _)) x hx]
    rw [hB_eq (m := m) hm₀m hfuv (hfix_le w (le_max_right _ _)), hB_eq (m := m) hm₀m (hfix_le u (le_trans (le_max_left _ _) (le_max_left _ _))) (hfix_le w (le_max_right _ _)),
      hB_eq (m := m) hm₀m (hfix_le v (le_trans (le_max_right _ _) (le_max_left _ _))) (hfix_le w (le_max_right _ _))]
    change localNormFactor 𝔫 (levelU 𝔫 𝔭 m) * peterssonInnerLevel k (levelU 𝔫 𝔭 m) (u.1 + v.1) w.1 = _
    rw [peterssonInnerLevel_add_left (isOpen_levelU 𝔫 𝔭 m) (isCompact_levelU 𝔫 𝔭 m) (hCusp_le u (le_trans (le_max_left _ _) (le_max_left _ _))) (hCusp_le v (le_trans (le_max_right _ _) (le_max_left _ _))) (hCusp_le w (le_max_right _ _)), mul_add]
  have hsmul : ∀ (c : ℂ) (u v : localSubrep 𝔭 f), B (c • u) v = starRingEnd ℂ c * B u v := fun c u v ↦ by
    let m := max (fixM u) (fixM v); have hm₀m : m₀ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
    have hfcu : ∀ x ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 x) (c • u).1 = (c • u).1 := fun x hx ↦ by change rightTranslate (singlePlaceGL 𝔭 x) (c • u.1) = c • u.1; rw [map_smul, hfix_le u (le_max_left _ _) x hx]
    rw [hB_eq (m := m) hm₀m hfcu (hfix_le v (le_max_right _ _)), hB_eq (m := m) hm₀m (hfix_le u (le_max_left _ _)) (hfix_le v (le_max_right _ _))]
    change localNormFactor 𝔫 (levelU 𝔫 𝔭 m) * peterssonInnerLevel k (levelU 𝔫 𝔭 m) (c • u.1) v.1 = _; rw [peterssonInnerLevel_smul_left]; ring
  have hsymm : ∀ u v : localSubrep 𝔭 f, B u v = starRingEnd ℂ (B v u) := fun u v ↦ by
    let m := max (fixM u) (fixM v); have hstar : starRingEnd ℂ (localNormFactor 𝔫 (levelU 𝔫 𝔭 m)) = localNormFactor 𝔫 (levelU 𝔫 𝔭 m) := by simp [localNormFactor]
    change localNormFactor 𝔫 (levelU 𝔫 𝔭 m) * peterssonInnerLevel k (levelU 𝔫 𝔭 m) u.1 v.1 =
      starRingEnd ℂ (localNormFactor 𝔫 (levelU 𝔫 𝔭 (max (fixM v) (fixM u))) * peterssonInnerLevel k (levelU 𝔫 𝔭 (max (fixM v) (fixM u))) v.1 u.1)
    rw [max_comm (fixM v) (fixM u), map_mul, hstar, peterssonInnerLevel_conj_symm]
  have hpos : ∀ v : localSubrep 𝔭 f, v ≠ 0 → B v v ≠ 0 := fun v hv ↦ by
    have hpd := peterssonInnerLevel_pos_def (isOpen_levelU 𝔫 𝔭 (fixM v)) (isCompact_levelU 𝔫 𝔭 (fixM v)) (hCusp_le v le_rfl) (fun h0 ↦ hv (Subtype.ext h0))
    have hne : peterssonInnerLevel k (levelU 𝔫 𝔭 (fixM v)) v.1 v.1 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hpd; exact lt_irrefl 0 hpd.1
    have := finite_quotient_of_le (isOpen_levelU 𝔫 𝔭 (fixM v)) (isCompact_level1 F 𝔫.1)
    have h1 : ((levelU 𝔫 𝔭 (fixM v)).relIndex (K1 𝔫) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have h2 : ((centerIn (F := F) (levelU 𝔫 𝔭 (fixM v))).relIndex (centerIn (K1 𝔫)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (relIndex_centerIn_pos_of_le (isOpen_levelU 𝔫 𝔭 (fixM v)) (isCompact_level1 F 𝔫.1)).ne'
    change localNormFactor 𝔫 (levelU 𝔫 𝔭 (max (fixM v) (fixM v))) * peterssonInnerLevel k (levelU 𝔫 𝔭 (max (fixM v) (fixM v))) v.1 v.1 ≠ 0
    rw [max_self]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero h1) h2) hne
  let H : Subgroup (GL (Fin 2) (New.LocField 𝔭)) :=
    { carrier := {g | ∀ u v : localSubrep 𝔭 f, B ⟨rightTranslate (singlePlaceGL 𝔭 g) u.1, rightTranslate_mem_localSubrep 𝔭 f g u.2⟩ ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1, rightTranslate_mem_localSubrep 𝔭 f g v.2⟩ = B u v}
      one_mem' := fun u v ↦ by congr 1 <;> exact Subtype.ext (by ext z x; simp [rightTranslate])
      mul_mem' {g₁ g₂} hg₁ hg₂ u v := by
        have hc : ∀ w : AdelicFn F, rightTranslate (singlePlaceGL 𝔭 (g₁ * g₂)) w = rightTranslate (singlePlaceGL 𝔭 g₁) (rightTranslate (singlePlaceGL 𝔭 g₂) w) := fun w ↦ by ext z x; simp [rightTranslate, map_mul, mul_assoc]
        rw [show (⟨rightTranslate (singlePlaceGL 𝔭 (g₁ * g₂)) u.1, _⟩ : localSubrep 𝔭 f) = ⟨rightTranslate (singlePlaceGL 𝔭 g₁) (rightTranslate (singlePlaceGL 𝔭 g₂) u.1), rightTranslate_mem_localSubrep 𝔭 f g₁ (rightTranslate_mem_localSubrep 𝔭 f g₂ u.2)⟩ from Subtype.ext (hc u.1),
          show (⟨rightTranslate (singlePlaceGL 𝔭 (g₁ * g₂)) v.1, _⟩ : localSubrep 𝔭 f) = ⟨rightTranslate (singlePlaceGL 𝔭 g₁) (rightTranslate (singlePlaceGL 𝔭 g₂) v.1), rightTranslate_mem_localSubrep 𝔭 f g₁ (rightTranslate_mem_localSubrep 𝔭 f g₂ v.2)⟩ from Subtype.ext (hc v.1)]
        exact (hg₁ ⟨_, rightTranslate_mem_localSubrep 𝔭 f g₂ u.2⟩ ⟨_, rightTranslate_mem_localSubrep 𝔭 f g₂ v.2⟩).trans (hg₂ u v)
      inv_mem' {g} hg u v := by
        have hc : ∀ w : AdelicFn F, rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate (singlePlaceGL 𝔭 g⁻¹) w) = w := fun w ↦ by ext z x; simp [rightTranslate, mul_assoc]
        have h1 := hg ⟨rightTranslate (singlePlaceGL 𝔭 g⁻¹) u.1, rightTranslate_mem_localSubrep 𝔭 f g⁻¹ u.2⟩ ⟨rightTranslate (singlePlaceGL 𝔭 g⁻¹) v.1, rightTranslate_mem_localSubrep 𝔭 f g⁻¹ v.2⟩
        rw [show (⟨rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate (singlePlaceGL 𝔭 g⁻¹) u.1), _⟩ : localSubrep 𝔭 f) = u from Subtype.ext (hc u.1),
          show (⟨rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate (singlePlaceGL 𝔭 g⁻¹) v.1), _⟩ : localSubrep 𝔭 f) = v from Subtype.ext (hc v.1)] at h1
        exact h1.symm }
  have h_inv_step : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (u v : localSubrep 𝔭 f),
      (∀ (m : ℕ) (u' v' : localSubrep 𝔭 f), m₀ ≤ m → u'.1 ∈ CuspForms k (levelU 𝔫 𝔭 m) → v'.1 ∈ CuspForms k (levelU 𝔫 𝔭 m) →
        rightTranslate (singlePlaceGL 𝔭 g) u'.1 ∈ CuspForms k (levelU 𝔫 𝔭 m) → rightTranslate (singlePlaceGL 𝔭 g) v'.1 ∈ CuspForms k (levelU 𝔫 𝔭 m) →
        peterssonInnerLevel k (levelU 𝔫 𝔭 m) (rightTranslate (singlePlaceGL 𝔭 g) u'.1) (rightTranslate (singlePlaceGL 𝔭 g) v'.1) = peterssonInnerLevel k (levelU 𝔫 𝔭 m) u'.1 v'.1) →
      B ⟨rightTranslate (singlePlaceGL 𝔭 g) u.1, rightTranslate_mem_localSubrep 𝔭 f g u.2⟩ ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1, rightTranslate_mem_localSubrep 𝔭 f g v.2⟩ = B u v := fun g u v hpet ↦ by
    let u' : localSubrep 𝔭 f := ⟨rightTranslate (singlePlaceGL 𝔭 g) u.1, rightTranslate_mem_localSubrep 𝔭 f g u.2⟩
    let v' : localSubrep 𝔭 f := ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1, rightTranslate_mem_localSubrep 𝔭 f g v.2⟩
    let m := max (max (fixM u) (fixM v)) (max (fixM u') (fixM v')); have hm₀m : m₀ ≤ m := (le_max_left _ _).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [hB_eq (m := m) hm₀m (hfix_le u' (le_trans (le_max_left _ _) (le_max_right _ _))) (hfix_le v' (le_trans (le_max_right _ _) (le_max_right _ _))),
      hB_eq (m := m) hm₀m (hfix_le u (le_trans (le_max_left _ _) (le_max_left _ _))) (hfix_le v (le_trans (le_max_right _ _) (le_max_left _ _)))]
    exact congrArg _ (hpet m u v hm₀m (hCusp_le u (le_trans (le_max_left _ _) (le_max_left _ _))) (hCusp_le v (le_trans (le_max_right _ _) (le_max_left _ _)))
      (hCusp_le u' (le_trans (le_max_left _ _) (le_max_right _ _))) (hCusp_le v' (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hof_norm : ∀ g : GL (Fin 2) (New.LocField 𝔭), (∀ m, m₀ ≤ m → (levelU 𝔫 𝔭 m).map (MulAut.conj (singlePlaceGL 𝔭 g)).toMonoidHom = levelU 𝔫 𝔭 m) → g ∈ H := fun g hnorm u v ↦
    h_inv_step g u v fun m _ _ hm hu hv _ _ ↦ by have hrt := peterssonInnerLevel_rightTranslate (isOpen_levelU 𝔫 𝔭 m) (isCompact_levelU 𝔫 𝔭 m) (singlePlaceGL 𝔭 g) hu hv; rwa [hnorm m hm] at hrt
  have hGL_K : GL2LocInt 𝔭 ≤ H := fun g hg ↦ hof_norm g fun m hm ↦ singlePlaceGL_normalizes_levelU ((localPrincipalCong_antitone 𝔭 hm).trans hm₀_le) hg
  have hZ : Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer 𝔭) ∈ H := hof_norm _ fun m _ ↦ by
    have hcent := Subgroup.mem_center_iff.mp (singlePlaceGL_scalar_mem_center 𝔭 (New.uniformizer 𝔭))
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, ← hcent y] using hy, fun hx ↦ ⟨x, hx, by rw [← hcent x, mul_inv_cancel_right]⟩⟩
  have hD : TauCeti.diagGL ![New.uniformizer 𝔭, (1 : (New.LocField 𝔭)ˣ)] ∈ H := fun u v ↦ h_inv_step _ u v fun m _ _ hm hu hv hu' hv' ↦
    petersson_diag_unif_inv ((localPrincipalCong_antitone 𝔭 hm).trans hm₀_le) hu hv hu' hv'
  have htop := GL2_generated_by_GL2LocInt_scalar_diag 𝔭 H hGL_K hZ hD
  exact ⟨B, hadd, hsmul, hsymm, hpos, fun g u v ↦ (htop ▸ Subgroup.mem_top g) u v⟩

end Lib.HilbertModularForms
