module

public import Lib.HilbertGalois.Quaternion.DetTwistForms
public import Lib.HilbertGalois.Quaternion.QuadTwistedBergman
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Mathlib.Tactic.Lemma

/-!
# Convolution intertwining and `SupportedOnTrUnitDetPos` transfer for `DetTwistForms`

* `detTwistFn_inv_gl2ConvOp`: `detTwistFn F ρ⁻¹ (gl2ConvOp (quadRamCore F d 𝔫) φ_ψ f)` equals
  `Nat.card (QuadRamQuot F d 𝔫) • gl2ConvOp (K1 𝔪) (detTwistTestFn F ρ φ_ψ) (detTwistFn F ρ⁻¹ f)`.
* `supportedOnTrUnitDetPos_detTwistTestFn`: transfers `SupportedOnTrUnitDetPos v₀ φ` to
  `detTwistTestFn F ρ (quadRamTestProj F d 𝔫 ψ φ)` when `v₀ ∉ quadRamSet F d`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma singlePlace_mem_quadRamBase {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {v₀ : HeightOneSpectrum (𝓞 F)} (hv₀ : v₀ ∉ quadRamSet F d)
    {u : GL (Fin 2) (New.𝔸f F)} (hu : u ∈ K1 𝔫) :
    singlePlaceGL v₀ (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u) ∈
      quadRamBaseSubgroup F d 𝔫 := by
  let uloc := Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u
  let M := singlePlaceGL v₀ uloc
  have hK1 : M ∈ K1 𝔫 := mem_K1_of_pointwise fun v ↦ by
    by_cases hv : v = v₀
    · subst hv
      refine ⟨𝔫, u, hu, le_rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · exact singlePlaceGL_apply_self v uloc i j
      · rw [← map_inv (singlePlaceGL v) uloc, singlePlaceGL_apply_self]
        rfl
    · refine ⟨𝔫, 1, (K1 𝔫).one_mem, le_rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [singlePlaceGL_apply_ne v₀ uloc i j hv]; by_cases hij : i = j <;> simp [hij]
      · rw [← map_inv (singlePlaceGL v₀) uloc, singlePlaceGL_apply_ne v₀ uloc⁻¹ i j hv]
        by_cases hij : i = j <;> simp [hij]
  refine Subgroup.mem_inf.mpr ⟨hK1, ?_⟩
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  intro v hv
  have hne : v ≠ v₀ := fun h ↦ hv₀ (h ▸ hv)
  have h1 : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) M = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    change ((singlePlaceGL v₀ uloc : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) i j v =
      (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j
    rw [singlePlaceGL_apply_ne v₀ uloc i j hne]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h1]
  exact (localRamBaseSubgroup v).one_mem

theorem supportedOnTrUnitDetPos_detTwistTestFn {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} (ρ : (New.𝔸f F)ˣ →* ℂˣ)
    {v₀ : HeightOneSpectrum (𝓞 F)} (hv₀ : v₀ ∉ quadRamSet F d)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (htr : SupportedOnTrUnitDetPos v₀ φ) :
    SupportedOnTrUnitDetPos v₀ (detTwistTestFn F ρ (quadRamTestProj F d 𝔫 ψ φ)) := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  intro x hx
  have hproj : quadRamTestProj F d 𝔫 ψ φ x ≠ 0 := fun h0 ↦ hx (by simp [detTwistTestFn, h0])
  have hex : ∃ q₁ q₂ : QuadRamQuot F d 𝔫, φ (q₁.out.1 * x * q₂.out.1) ≠ 0 := by
    by_contra! hzero
    apply hproj
    simp [quadRamTestProj, hzero]
  obtain ⟨q₁, q₂, hne⟩ := hex
  let u₁ := q₁.out.1
  let u₂ := q₂.out.1
  have hu₁_K1 : u₁ ∈ K1 𝔫 := K1_quadRamModulus_le F d 𝔫 q₁.out.2
  have hu₂_K1 : u₂ ∈ K1 𝔫 := K1_quadRamModulus_le F d 𝔫 q₂.out.2
  have hord : 2 ≤ detOrdAt v₀ x := by
    have h1 := (htr (u₁ * x * u₂) hne).1
    rw [detOrdAt_mul, detOrdAt_mul, detOrdAt_mem_K1 v₀ 𝔫 hu₁_K1,
      detOrdAt_mem_K1 v₀ 𝔫 hu₂_K1, zero_add, add_zero] at h1
    exact h1
  refine ⟨hord, ?_⟩
  let u₁' := singlePlaceGL v₀ (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u₁)
  let u₂' := singlePlaceGL v₀ (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u₂)
  have hu₁' : u₁' ∈ quadRamBaseSubgroup F d 𝔫 := singlePlace_mem_quadRamBase F hv₀ hu₁_K1
  have hu₂' : u₂' ∈ quadRamBaseSubgroup F d 𝔫 := singlePlace_mem_quadRamBase F hv₀ hu₂_K1
  have hne' : φ (u₁'⁻¹ * (u₁ * x * u₂) * u₂'⁻¹) ≠ 0 := by
    rwa [hφ.2.1 u₂'⁻¹ ((quadRamBaseSubgroup F d 𝔫).inv_mem hu₂'),
      hφ.1 u₁'⁻¹ ((quadRamBaseSubgroup F d 𝔫).inv_mem hu₁')]
  have htr' := (htr _ hne').2
  have hev_u₁ : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u₁' =
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u₁ := by
    apply Units.ext; apply Matrix.ext; intro i j
    exact singlePlaceGL_apply_self v₀ _ i j
  have hev_u₂ : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u₂' =
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) u₂ := by
    apply Units.ext; apply Matrix.ext; intro i j
    exact singlePlaceGL_apply_self v₀ _ i j
  have hev_eq : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀)
      (u₁'⁻¹ * (u₁ * x * u₂) * u₂'⁻¹) =
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) x := by
    simp only [map_mul, map_inv, hev_u₁, hev_u₂]
    group
  have h00 : ((u₁'⁻¹ * (u₁ * x * u₂) * u₂'⁻¹ : GL (Fin 2) (New.𝔸f F)) :
      Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 0 0 v₀ =
      (x : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 0 0 v₀ :=
    congrFun (congrFun (congrArg (fun M : GL (Fin 2) (New.LocField v₀) ↦ M.1) hev_eq) 0) 0
  have h11 : ((u₁'⁻¹ * (u₁ * x * u₂) * u₂'⁻¹ : GL (Fin 2) (New.𝔸f F)) :
      Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 1 1 v₀ =
      (x : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 1 1 v₀ :=
    congrFun (congrFun (congrArg (fun M : GL (Fin 2) (New.LocField v₀) ↦ M.1) hev_eq) 1) 1
  rwa [h00, h11] at htr'

/-- Decomposition `G ⧸ K'' ≃ (G ⧸ K₁(𝔪)) × (K₁(𝔪) ⧸ K'')`. -/
private def cosetSplitEquiv (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    (GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫)) × QuadRamQuot F d 𝔫 ≃
      GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 where
  toFun p := QuotientGroup.mk (p.1.out * p.2.out.1)
  invFun q :=
    let q₁ : GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫) := QuotientGroup.mk q.out
    (q₁, QuotientGroup.mk ⟨q₁.out⁻¹ * q.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)⟩)
  left_inv p := by
    have hq₁ : (QuotientGroup.mk (s := K1 (quadRamModulus F d 𝔫))
        (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out) = p.1 := by
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (p.1.out * p.2.out.1)
      rw [hk₀]
      conv_rhs => rw [← QuotientGroup.out_eq' p.1]
      exact QuotientGroup.eq.mpr (by
        rw [show (p.1.out * p.2.out.1 * k₀.1)⁻¹ * p.1.out = (p.2.out.1 * k₀.1)⁻¹ by group]
        exact (K1 _).inv_mem ((K1 _).mul_mem p.2.out.2 (quadRamCore_le_K1 F d 𝔫 k₀.2)))
    refine Prod.ext hq₁ ?_
    dsimp only
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (p.1.out * p.2.out.1)
    conv_rhs => rw [← QuotientGroup.out_eq' p.2]
    apply QuotientGroup.eq.mpr
    change (((QuotientGroup.mk (s := K1 (quadRamModulus F d 𝔫))
        (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out).out⁻¹ *
      (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out)⁻¹ * p.2.out.1) ∈
      quadRamCore F d 𝔫
    rw [hq₁, hk₀, show (p.1.out⁻¹ * (p.1.out * p.2.out.1 * k₀.1))⁻¹ * p.2.out.1 = k₀.1⁻¹ by group]
    exact (quadRamCore F d 𝔫).inv_mem k₀.2
  right_inv q := by
    dsimp only
    let q₁ : GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫) := QuotientGroup.mk q.out
    let u : QuadRamQuot F d 𝔫 :=
      QuotientGroup.mk ⟨q₁.out⁻¹ * q.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)⟩
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul
      ((quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫)))
      ⟨q₁.out⁻¹ * q.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)⟩
    have hk₀' : u.out.1 = q₁.out⁻¹ * q.out * k₀.1.1 := congrArg Subtype.val hk₀
    change QuotientGroup.mk (s := quadRamCore F d 𝔫) (q₁.out * u.out.1) = q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.mpr ?_
    rw [hk₀', show (q₁.out * (q₁.out⁻¹ * q.out * k₀.1.1))⁻¹ * q.out = k₀.1.1⁻¹ by group]
    exact (quadRamCore F d 𝔫).inv_mem k₀.2

theorem detTwistFn_inv_gl2ConvOp [NumberField.IsTotallyReal F] {k : ℤ} {d : ℕ}
    {𝔫 : (Ideal (𝓞 F))⁰} {ψ : QuadRamChar F d 𝔫} {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_K1 : ∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u)
    (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    {f : AdelicFn F} (hf : f ∈ CuspFormsIso F k d 𝔫 ψ) :
    detTwistFn F ρ⁻¹ (gl2ConvOp (quadRamCore F d 𝔫) (quadRamTestProj F d 𝔫 ψ φ) f) =
      (Nat.card (QuadRamQuot F d 𝔫) : ℂ) •
        gl2ConvOp (K1 (quadRamModulus F d 𝔫)) (detTwistTestFn F ρ (quadRamTestProj F d 𝔫 ψ φ))
          (detTwistFn F ρ⁻¹ f) := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  let φ_ψ := quadRamTestProj F d 𝔫 ψ φ
  let Φ_ψ := detTwistTestFn F ρ φ_ψ
  let f₀ := detTwistFn F ρ⁻¹ f
  have hφ_ψ : IsGL2TestFn (quadRamCore F d 𝔫) φ_ψ := isGL2TestFn_quadRamTestProj F ψ hφ
  have hΦ_ψ : IsGL2TestFn (K1 (quadRamModulus F d 𝔫)) Φ_ψ :=
    isGL2TestFn_K1_detTwistTestFn F hρ_K1 hφ
  have hf₀_cusp : f₀ ∈ CuspForms k (K1 (quadRamModulus F d 𝔫)) :=
    detTwistFn_inv_mem_cuspForms_K1 F hρ_K1 hρ_pos hf
  ext z g
  change ((ρ⁻¹ g.det : ℂ)) * ∑' q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫,
      φ_ψ q.out * f z (g * q.out) =
    (Nat.card (QuadRamQuot F d 𝔫) : ℂ) * ∑' q₁ : GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫),
      Φ_ψ q₁.out * f₀ z (g * q₁.out)
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hsumm : Summable fun q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 ↦
      φ_ψ q.out * f z (g * q.out) :=
    summable_of_ne_finset_zero (s := hφ_ψ.2.2.toFinset) fun q hq ↦ by
      simp [show φ_ψ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
  rw [← hsumm.tsum_mul_left]
  have hterm (q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) :
      ((ρ g.det : ℂ)⁻¹) * (φ_ψ q.out * f z (g * q.out)) = Φ_ψ q.out * f₀ z (g * q.out) := by
    have hf_eq : f z (g * q.out) = (ρ (g * q.out).det : ℂ) * f₀ z (g * q.out) := by
      simp [f₀, ← mul_assoc]
    rw [hf_eq, map_mul, map_mul, Units.val_mul]
    have hne : (ρ g.det : ℂ) ≠ 0 := Units.ne_zero _
    dsimp only [Φ_ψ, detTwistTestFn]
    field_simp [hne]
  simp_rw [hterm]
  rw [← (cosetSplitEquiv F d 𝔫).tsum_eq]
  have hp_eq (p : (GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫)) × QuadRamQuot F d 𝔫) :
      Φ_ψ (cosetSplitEquiv F d 𝔫 p).out * f₀ z (g * (cosetSplitEquiv F d 𝔫 p).out) =
        Φ_ψ p.1.out * f₀ z (g * p.1.out) := by
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (p.1.out * p.2.out.1)
    change Φ_ψ (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out *
        f₀ z (g * (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out) = _
    rw [hk₀]
    have hmem : p.2.out.1 * k₀.1 ∈ K1 (quadRamModulus F d 𝔫) :=
      (K1 _).mul_mem p.2.out.2 (quadRamCore_le_K1 F d 𝔫 k₀.2)
    rw [mul_assoc p.1.out, hΦ_ψ.2.1 _ hmem, ← mul_assoc g,
      mem_invariantSubmodule_iff.mp hf₀_cusp.1.1.1.2 _ hmem]
  simp_rw [hp_eq]
  have hsumm_prod : Summable fun p : (GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫)) ×
      QuadRamQuot F d 𝔫 ↦ Φ_ψ p.1.out * f₀ z (g * p.1.out) :=
    summable_of_ne_finset_zero (s := hΦ_ψ.2.2.toFinset ×ˢ Finset.univ) fun p hp ↦ by
      have hp1 : p.1 ∉ hΦ_ψ.2.2.toFinset :=
        fun h ↦ hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      simp [show Φ_ψ p.1.out = 0 by simpa [Set.Finite.mem_toFinset] using hp1]
  rw [hsumm_prod.tsum_prod' fun _ ↦ Summable.of_finite]
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have hsumm₁ : Summable fun q₁ : GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫) ↦
      Φ_ψ q₁.out * f₀ z (g * q₁.out) :=
    summable_of_ne_finset_zero (s := hΦ_ψ.2.2.toFinset) fun q₁ hq₁ ↦ by
      simp [show Φ_ψ q₁.out = 0 by simpa [Set.Finite.mem_toFinset] using hq₁]
  rw [hsumm₁.tsum_mul_left]

end Lib.HilbertGalois
