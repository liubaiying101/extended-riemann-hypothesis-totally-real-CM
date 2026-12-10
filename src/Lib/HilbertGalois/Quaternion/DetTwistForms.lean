module

public import Lib.HilbertGalois.Quaternion.LevelIsotypic
public import Lib.HilbertGalois.Quaternion.OddDetVanishing
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Determinant-character twist of `CuspFormsIso` and test functions

For a character `ψ : QuadRamChar F d 𝔫` and an extension `ρ : (New.𝔸f F)ˣ →* ℂˣ` trivial on
`GL2Plus F` and agreeing with `ψ` on `det(K₁(𝔪))`:
* `detTwistCuspEquiv`: `CuspFormsIso F k d 𝔫 ψ ≃ₗ[ℂ] CuspForms k (K1 (quadRamModulus F d 𝔫))`.
* `quadRamTestProj`, `detTwistTestFn`: the `(ψ, ψ)`-bi-isotypic projector on `K''`-test functions
  and its `ρ ∘ det`-twist, preserving `IsGL2TestFn (K1 𝔪)` and `SupportedOnTrUnitDetPos v₀`
  (when `v₀ ∉ quadRamSet F d`).
* `detTwistFn_inv_gl2ConvOp`: intertwines `gl2ConvOp (quadRamCore F d 𝔫) φ_ψ` with
  `|QuadRamQuot F d 𝔫| • gl2ConvOp (K1 𝔪) (φ_ψ · ρ ∘ det)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section TwistForms

variable [NumberField.IsTotallyReal F]

/-- Pointwise twist of an adelic function by `ρ ∘ det`. -/
def detTwistFn (ρ : (New.𝔸f F)ˣ →* ℂˣ) (f : AdelicFn F) : AdelicFn F :=
  fun z g ↦ (ρ g.det : ℂ) * f z g

omit [Algebra F New.Ω] [NumberField.IsTotallyReal F] in
@[simp]
theorem detTwistFn_apply (ρ : (New.𝔸f F)ˣ →* ℂˣ) (f : AdelicFn F)
    (z : HilbertHalfSpace F) (g : GL (Fin 2) (New.𝔸f F)) :
    detTwistFn F ρ f z g = (ρ g.det : ℂ) * f z g :=
  rfl

omit [Algebra F New.Ω] [NumberField.IsTotallyReal F] in
@[simp]
theorem detTwistFn_inv_cancel (ρ : (New.𝔸f F)ˣ →* ℂˣ) (f : AdelicFn F) :
    detTwistFn F ρ⁻¹ (detTwistFn F ρ f) = f := by
  ext z g
  simp [detTwistFn]

omit [Algebra F New.Ω] [NumberField.IsTotallyReal F] in
@[simp]
theorem detTwistFn_cancel_inv (ρ : (New.𝔸f F)ˣ →* ℂˣ) (f : AdelicFn F) :
    detTwistFn F ρ (detTwistFn F ρ⁻¹ f) = f := by
  ext z g
  simp [detTwistFn]

omit [Algebra F New.Ω] in
private lemma detTwistFn_automorphic {k : ℤ} {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1)
    {f : AdelicFn F} (hf : f ∈ automorphicSubmodule (F := F) k) :
    detTwistFn F ρ f ∈ automorphicSubmodule (F := F) k := by
  rw [mem_automorphicSubmodule_iff]
  intro γ hγ g
  have heq : (fun w ↦ detTwistFn F ρ f w (diagEmb γ * g)) =
      (ρ g.det : ℂ) • (fun w ↦ f w (diagEmb γ * g)) := by
    ext w
    simp [detTwistFn, map_mul, hρ_pos γ hγ]
  rw [heq]
  ext z
  change (slashLinear k γ ((ρ g.det : ℂ) • fun w ↦ f w (diagEmb γ * g))) z =
    (ρ g.det : ℂ) * f z g
  rw [(slashLinear k γ).map_smul]
  change (ρ g.det : ℂ) * slashLinear k γ (fun w ↦ f w (diagEmb γ * g)) z = _
  rw [slashLinear_apply, congr_fun (mem_automorphicSubmodule_iff.mp hf γ hγ g) z]

theorem detTwistFn_inv_mem_cuspForms_K1 {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_K1 : ∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u)
    (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1)
    {f : AdelicFn F} (hf : f ∈ CuspFormsIso F k d 𝔫 ψ) :
    detTwistFn F ρ⁻¹ f ∈ CuspForms k (K1 (quadRamModulus F d 𝔫)) := by
  obtain ⟨hf_cusp, hf_iso⟩ := (mem_cuspFormsIso_iff F).mp hf
  have hρinv_pos : ∀ γ ∈ GL2Plus F, ρ⁻¹ (diagEmb γ).det = 1 := fun γ hγ ↦ by
    simp [hρ_pos γ hγ]
  refine ⟨⟨⟨⟨detTwistFn_automorphic F hρinv_pos hf_cusp.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change detTwistFn F ρ⁻¹ f ∈ invariantSubmodule (K1 (quadRamModulus F d 𝔫))
    rw [mem_invariantSubmodule_iff]
    intro u hu z g
    have hfu := congr_fun (congr_fun (hf_iso ⟨u, hu⟩) z) g
    change f z (g * u) = evalQuadRamChar F ψ ⟨u, hu⟩ * f z g at hfu
    simp only [detTwistFn, map_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Units.val_mul,
      hfu, hρ_K1 ⟨u, hu⟩]
    have hne : evalQuadRamChar F ψ ⟨u, hu⟩ ≠ 0 := by
      rcases quadRamChar_eq_one_or_neg_one F ψ (QuotientGroup.mk ⟨u, hu⟩) with h | h <;>
        simp [evalQuadRamChar, h]
    field_simp [hne]
  · intro g; exact (hf_cusp.1.1.2 g).smul _
  · intro g; simpa [detTwistFn, smul_eq_mul] using (hf_cusp.1.2 g).const_smul_left ((ρ g.det : ℂ)⁻¹)
  · intro g; simpa [detTwistFn, smul_eq_mul, smul_zero] using (hf_cusp.2 g).const_smul ((ρ g.det : ℂ)⁻¹)

theorem detTwistFn_mem_cuspFormsIso {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_K1 : ∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u)
    (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 (quadRamModulus F d 𝔫))) :
    detTwistFn F ρ f ∈ CuspFormsIso F k d 𝔫 ψ := by
  rw [mem_cuspFormsIso_iff]
  refine ⟨⟨⟨⟨⟨detTwistFn_automorphic F hρ_pos hf.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change detTwistFn F ρ f ∈ invariantSubmodule (quadRamCore F d 𝔫)
    rw [mem_invariantSubmodule_iff]
    intro u hu z g
    have huK1 : u ∈ K1 (quadRamModulus F d 𝔫) := quadRamCore_le_K1 F d 𝔫 hu
    have hev : (ρ u.det : ℂ) = 1 :=
      (hρ_K1 ⟨u, huK1⟩).trans (evalQuadRamChar_eq_one_of_mem F ψ hu)
    simp only [detTwistFn, map_mul, Units.val_mul, hev, mul_one,
      mem_invariantSubmodule_iff.mp hf.1.1.1.2 u huK1 z g]
  · intro g; exact (hf.1.1.2 g).smul _
  · intro g; simpa [detTwistFn, smul_eq_mul] using (hf.1.2 g).const_smul_left ((ρ g.det : ℂ))
  · intro g; simpa [detTwistFn, smul_eq_mul, smul_zero] using (hf.2 g).const_smul ((ρ g.det : ℂ))
  · intro u
    ext z g
    change detTwistFn F ρ f z (g * u.1) = evalQuadRamChar F ψ u * detTwistFn F ρ f z g
    have hinv : f z (g * u.1) = f z g := mem_invariantSubmodule_iff.mp hf.1.1.1.2 u.1 u.2 z g
    simp only [detTwistFn, map_mul, Units.val_mul, hρ_K1 u, hinv]
    ring

/-- Linear isomorphism `S^{ψ} ≃ₗ[ℂ] CuspForms k (K₁(𝔪))` given by `detTwistFn F ρ⁻¹`. -/
def detTwistCuspEquiv {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_K1 : ∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u)
    (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1) :
    CuspFormsIso F k d 𝔫 ψ ≃ₗ[ℂ] CuspForms k (K1 (quadRamModulus F d 𝔫)) where
  toFun f := ⟨detTwistFn F ρ⁻¹ f.1, detTwistFn_inv_mem_cuspForms_K1 F hρ_K1 hρ_pos f.2⟩
  map_add' _ _ := Subtype.ext (by ext z g; simp [detTwistFn, mul_add])
  map_smul' _ _ := Subtype.ext (by ext z g; simp [detTwistFn]; ring)
  invFun f := ⟨detTwistFn F ρ f.1, detTwistFn_mem_cuspFormsIso F hρ_K1 hρ_pos f.2⟩
  left_inv f := Subtype.ext (detTwistFn_cancel_inv F ρ f.1)
  right_inv f := Subtype.ext (detTwistFn_inv_cancel F ρ f.1)

end TwistForms

section TestFunctions

/-- `(ψ, ψ)`-bi-isotypic projection of a `quadRamCore`-bi-invariant test function `φ`. -/
def quadRamTestProj (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : QuadRamChar F d 𝔫)
    (φ : GL (Fin 2) (New.𝔸f F) → ℂ) : GL (Fin 2) (New.𝔸f F) → ℂ :=
  haveI := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  fun x ↦ ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) ^ 2 *
    ∑ q₁ : QuadRamQuot F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
      ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1)

/-- Twist of a test function on `GL₂(𝔸ᶠ)` by `ρ ∘ det`. -/
def detTwistTestFn (ρ : (New.𝔸f F)ˣ →* ℂˣ) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  fun x ↦ (ρ x.det : ℂ) * φ x

omit [Algebra F New.Ω] in
private lemma isGL2TestFn_of_subgroup_finite {U K : Subgroup (GL (Fin 2) (New.𝔸f F))}
    (hle : U ≤ K) (hfin : Finite (K ⧸ U.subgroupOf K))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn K φ) : IsGL2TestFn U φ := by
  refine ⟨fun u hu ↦ hφ.1 u (hle hu), fun u hu ↦ hφ.2.1 u (hle hu), ?_⟩
  let f : GL (Fin 2) (New.𝔸f F) ⧸ U →
      (GL (Fin 2) (New.𝔸f F) ⧸ K) × (K ⧸ U.subgroupOf K) := fun q ↦
    let qK : GL (Fin 2) (New.𝔸f F) ⧸ K := QuotientGroup.mk q.out
    have hmem : qK.out⁻¹ * q.out ∈ K :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' qK)
    (qK, QuotientGroup.mk ⟨qK.out⁻¹ * q.out, hmem⟩)
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hK := congrArg Prod.fst h
    have hU := congrArg Prod.snd h
    dsimp only [f] at hK hU
    have hqK : (QuotientGroup.mk (s := K) q₁.out).out = (QuotientGroup.mk (s := K) q₂.out).out :=
      congrArg Quotient.out hK
    have hmem : q₁.out⁻¹ * q₂.out ∈ U := by
      have hsub := QuotientGroup.eq.mp hU
      rw [Subgroup.mem_subgroupOf] at hsub
      change ((QuotientGroup.mk (s := K) q₁.out).out⁻¹ * q₁.out)⁻¹ *
        ((QuotientGroup.mk (s := K) q₂.out).out⁻¹ * q₂.out) ∈ U at hsub
      rw [hqK] at hsub
      simpa [mul_inv_rev, mul_assoc] using hsub
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.mpr hmem
  have hsub : {q : GL (Fin 2) (New.𝔸f F) ⧸ U | φ q.out ≠ 0} ⊆
      f ⁻¹' ({qK : GL (Fin 2) (New.𝔸f F) ⧸ K | φ qK.out ≠ 0} ×ˢ Set.univ) := by
    intro q hq
    refine ⟨?_, Set.mem_univ _⟩
    change φ (QuotientGroup.mk (s := K) q.out).out ≠ 0
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K q.out
    rwa [hk₀, hφ.2.1 k₀.1 k₀.2]
  exact ((hφ.2.2.prod Set.finite_univ).preimage hf_inj.injOn).subset hsub

theorem isGL2TestFn_quadRamCore_of_quadRamBase {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ) :
    IsGL2TestFn (quadRamCore F d 𝔫) φ :=
  isGL2TestFn_of_subgroup_finite F (quadRamCore_le F d 𝔫) (finite_quadRamBaseQuot F d 𝔫) hφ

private lemma quadRamTestProj_mul_aux {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (u₁ u₂ : K1 (quadRamModulus F d 𝔫)) (x : GL (Fin 2) (New.𝔸f F)) :
    quadRamTestProj F d 𝔫 ψ φ (u₁.1 * x * u₂.1) =
      evalQuadRamChar F ψ u₁ * evalQuadRamChar F ψ u₂ * quadRamTestProj F d 𝔫 ψ φ x := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  let a₁ : QuadRamQuot F d 𝔫 := QuotientGroup.mk u₁
  let a₂ : QuadRamQuot F d 𝔫 := QuotientGroup.mk u₂
  have hstep (q₁ q₂ : QuadRamQuot F d 𝔫) :
      φ (q₁.out.1 * (u₁.1 * x * u₂.1) * q₂.out.1) =
        φ ((q₁ * a₁).out.1 * x * (a₂ * q₂).out.1) := by
    obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ : ∃ k₁ ∈ quadRamCore F d 𝔫,
        q₁.out.1 * u₁.1 = k₁ * (q₁ * a₁).out.1 := by
      have hk' : (q₁ * a₁).out⁻¹ * (q₁.out * u₁) ∈
          (quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫)) := by
        refine QuotientGroup.eq.mp ?_
        rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
      have hk : ((q₁ * a₁).out⁻¹ * (q₁.out * u₁)).1 ∈ quadRamCore F d 𝔫 :=
        Subgroup.mem_subgroupOf.mp hk'
      refine ⟨(q₁ * a₁).out.1 * ((q₁ * a₁).out⁻¹ * (q₁.out * u₁)).1 * (q₁ * a₁).out.1⁻¹,
        quadRamCore_conj_mem F d 𝔫 (q₁ * a₁).out.2 hk, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_assoc (q₁ * a₁).out.1, mul_assoc ((q₁ * a₁).out.1⁻¹), mul_inv_cancel_left]
      exact (inv_mul_cancel_right _ _).symm
    obtain ⟨k₂, hk₂_mem, hk₂_eq⟩ : ∃ k₂ ∈ quadRamCore F d 𝔫,
        u₂.1 * q₂.out.1 = (a₂ * q₂).out.1 * k₂ := by
      have hk' : (a₂ * q₂).out⁻¹ * (u₂ * q₂.out) ∈
          (quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫)) := by
        refine QuotientGroup.eq.mp ?_
        rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
      have hk : ((a₂ * q₂).out⁻¹ * (u₂ * q₂.out)).1 ∈ quadRamCore F d 𝔫 :=
        Subgroup.mem_subgroupOf.mp hk'
      refine ⟨_, hk, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [← mul_assoc ((a₂ * q₂).out.1), mul_inv_cancel, one_mul]
    have hkill : φ (k₁ * ((q₁ * a₁).out.1 * x * ((a₂ * q₂).out.1 * k₂))) =
        φ ((q₁ * a₁).out.1 * x * (a₂ * q₂).out.1) := by
      rw [hφ.1 k₁ hk₁_mem, ← mul_assoc ((q₁ * a₁).out.1 * x), hφ.2.1 k₂ hk₂_mem]
    have hre : q₁.out.1 * (u₁.1 * x * u₂.1) * q₂.out.1 =
        k₁ * ((q₁ * a₁).out.1 * x * ((a₂ * q₂).out.1 * k₂)) := by
      calc q₁.out.1 * (u₁.1 * x * u₂.1) * q₂.out.1
          = (q₁.out.1 * u₁.1) * x * (u₂.1 * q₂.out.1) := by simp only [mul_assoc]
        _ = (k₁ * (q₁ * a₁).out.1) * x * ((a₂ * q₂).out.1 * k₂) := by rw [hk₁_eq, hk₂_eq]
        _ = k₁ * ((q₁ * a₁).out.1 * x * ((a₂ * q₂).out.1 * k₂)) := by simp only [mul_assoc]
    rw [hre, hkill]
  dsimp only [quadRamTestProj]
  have hsum_step : (∑ q₁ : QuadRamQuot F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
      ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) *
        φ (q₁.out.1 * (u₁.1 * x * u₂.1) * q₂.out.1)) =
      ∑ q₁ : QuadRamQuot F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
        ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) *
          φ ((q₁ * a₁).out.1 * x * (a₂ * q₂).out.1) :=
    Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by rw [hstep q₁ q₂]
  rw [hsum_step]
  have hrhs : evalQuadRamChar F ψ u₁ * evalQuadRamChar F ψ u₂ *
      ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹ ^ 2 * ∑ q₁ : QuadRamQuot F d 𝔫,
        ∑ q₂ : QuadRamQuot F d 𝔫,
          ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1)) =
      (Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹ ^ 2 *
        ((evalQuadRamChar F ψ u₁ * evalQuadRamChar F ψ u₂) *
          ∑ q₁ : QuadRamQuot F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
            ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1)) := by
    ring
  rw [hrhs]
  congr 1
  rw [show ∑ q₁ : QuadRamQuot F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
      ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ ((q₁ * a₁).out.1 * x * (a₂ * q₂).out.1) =
    ∑ q₁ : QuadRamQuot F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
      ψ (Additive.ofMul (q₁ * a₁⁻¹)) * ψ (Additive.ofMul (a₂⁻¹ * q₂)) *
        φ (q₁.out.1 * x * q₂.out.1) from by
    refine Fintype.sum_equiv (Equiv.mulRight a₁) _ _ fun q₁ ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulLeft a₂) _ _ fun q₂ ↦ ?_
    simp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  have hq₁ : ψ (Additive.ofMul (q₁ * a₁⁻¹)) = evalQuadRamChar F ψ u₁ * ψ (Additive.ofMul q₁) := by
    rw [ofMul_mul, AddChar.map_add_eq_mul, ofMul_inv, AddChar.map_neg_eq_inv, quadRamChar_inv_eq]
    change _ = ψ (Additive.ofMul a₁) * ψ (Additive.ofMul q₁)
    ring
  have hq₂ : ψ (Additive.ofMul (a₂⁻¹ * q₂)) = evalQuadRamChar F ψ u₂ * ψ (Additive.ofMul q₂) := by
    rw [ofMul_mul, AddChar.map_add_eq_mul, ofMul_inv, AddChar.map_neg_eq_inv, quadRamChar_inv_eq]
    change _ = ψ (Additive.ofMul a₂) * ψ (Additive.ofMul q₂)
    ring
  rw [hq₁, hq₂]
  ring

theorem quadRamTestProj_mul_left {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (u : K1 (quadRamModulus F d 𝔫)) (x : GL (Fin 2) (New.𝔸f F)) :
    quadRamTestProj F d 𝔫 ψ φ (u.1 * x) = evalQuadRamChar F ψ u * quadRamTestProj F d 𝔫 ψ φ x := by
  simpa using quadRamTestProj_mul_aux F ψ hφ u 1 x

theorem quadRamTestProj_mul_right {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (u : K1 (quadRamModulus F d 𝔫)) (x : GL (Fin 2) (New.𝔸f F)) :
    quadRamTestProj F d 𝔫 ψ φ (x * u.1) = evalQuadRamChar F ψ u * quadRamTestProj F d 𝔫 ψ φ x := by
  simpa using quadRamTestProj_mul_aux F ψ hφ 1 u x

theorem isGL2TestFn_quadRamTestProj {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ) :
    IsGL2TestFn (quadRamCore F d 𝔫) (quadRamTestProj F d 𝔫 ψ φ) := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  refine ⟨fun u hu x ↦ ?_, fun u hu x ↦ ?_, ?_⟩
  · have h := quadRamTestProj_mul_left F ψ hφ ⟨u, quadRamCore_le_K1 F d 𝔫 hu⟩ x
    rwa [evalQuadRamChar_eq_one_of_mem F ψ hu, one_mul] at h
  · have h := quadRamTestProj_mul_right F ψ hφ ⟨u, quadRamCore_le_K1 F d 𝔫 hu⟩ x
    rwa [evalQuadRamChar_eq_one_of_mem F ψ hu, one_mul] at h
  · let S := hφ.2.2.toFinset
    let f : (GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) × QuadRamQuot F d 𝔫 ×
        QuadRamQuot F d 𝔫 → GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 :=
      fun ⟨q, q₁, q₂⟩ ↦ QuotientGroup.mk (q₁.out.1⁻¹ * q.out * q₂.out.1⁻¹)
    refine ((S ×ˢ Finset.univ ×ˢ Finset.univ).image f).finite_toSet.subset fun q hq ↦ ?_
    by_contra hnone
    apply hq
    have h0 (q₁ q₂ : QuadRamQuot F d 𝔫) : φ (q₁.out.1 * q.out * q₂.out.1) = 0 := by
      by_contra hne
      let r : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 :=
        QuotientGroup.mk (q₁.out.1 * q.out * q₂.out.1)
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫)
        (q₁.out.1 * q.out * q₂.out.1)
      have hrS : r ∈ S := by
        rw [Set.Finite.mem_toFinset]
        change φ r.out ≠ 0
        rwa [hk₀, hφ.2.1 k₀.1 k₀.2]
      apply hnone
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r, q₁, q₂), by simp [hrS], ?_⟩)
      dsimp only [f]
      rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      have hk : (q₁.out.1 * (q₁.out.1⁻¹ * r.out * q₂.out.1⁻¹) * q₂.out.1)⁻¹ *
          (q₁.out.1 * q.out * q₂.out.1) ∈ quadRamCore F d 𝔫 := by
        have h1 : q₁.out.1 * (q₁.out.1⁻¹ * r.out * q₂.out.1⁻¹) * q₂.out.1 = r.out := by
          simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
        rw [h1, hk₀]
        simp [mul_assoc]
      have hconj : (q₁.out.1⁻¹ * r.out * q₂.out.1⁻¹)⁻¹ * q.out =
          q₂.out.1 * ((q₁.out.1 * (q₁.out.1⁻¹ * r.out * q₂.out.1⁻¹) * q₂.out.1)⁻¹ *
            (q₁.out.1 * q.out * q₂.out.1)) * q₂.out.1⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [hconj]
      exact quadRamCore_conj_mem F d 𝔫 q₂.out.2 hk
    simp [quadRamTestProj, h0]

theorem isGL2TestFn_K1_detTwistTestFn {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_K1 : ∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ) :
    IsGL2TestFn (K1 (quadRamModulus F d 𝔫))
      (detTwistTestFn F ρ (quadRamTestProj F d 𝔫 ψ φ)) := by
  have hsq (u : K1 (quadRamModulus F d 𝔫)) : evalQuadRamChar F ψ u ^ 2 = 1 :=
    quadRamChar_sq_eq_one F ψ (QuotientGroup.mk u)
  refine ⟨fun u hu x ↦ ?_, fun u hu x ↦ ?_, ?_⟩
  · simp only [detTwistTestFn, map_mul, Units.val_mul, hρ_K1 ⟨u, hu⟩,
      quadRamTestProj_mul_left F ψ hφ ⟨u, hu⟩ x]
    calc
      evalQuadRamChar F ψ ⟨u, hu⟩ * (ρ x.det : ℂ) *
          (evalQuadRamChar F ψ ⟨u, hu⟩ * quadRamTestProj F d 𝔫 ψ φ x)
          = evalQuadRamChar F ψ ⟨u, hu⟩ ^ 2 *
              ((ρ x.det : ℂ) * quadRamTestProj F d 𝔫 ψ φ x) := by ring
      _ = (ρ x.det : ℂ) * quadRamTestProj F d 𝔫 ψ φ x := by rw [hsq ⟨u, hu⟩, one_mul]
  · simp only [detTwistTestFn, map_mul, Units.val_mul, hρ_K1 ⟨u, hu⟩,
      quadRamTestProj_mul_right F ψ hφ ⟨u, hu⟩ x]
    calc
      (ρ x.det : ℂ) * evalQuadRamChar F ψ ⟨u, hu⟩ *
          (evalQuadRamChar F ψ ⟨u, hu⟩ * quadRamTestProj F d 𝔫 ψ φ x)
          = evalQuadRamChar F ψ ⟨u, hu⟩ ^ 2 *
              ((ρ x.det : ℂ) * quadRamTestProj F d 𝔫 ψ φ x) := by ring
      _ = (ρ x.det : ℂ) * quadRamTestProj F d 𝔫 ψ φ x := by rw [hsq ⟨u, hu⟩, one_mul]
  · have hproj := (isGL2TestFn_quadRamTestProj F ψ hφ).2.2
    let p : GL (Fin 2) (New.𝔸f F) ⧸ K1 (quadRamModulus F d 𝔫) →
        GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 := fun q ↦ QuotientGroup.mk q.out
    have hp_inj : Function.Injective p := fun q₁ q₂ h ↦ by
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
      exact QuotientGroup.eq.mpr (quadRamCore_le_K1 F d 𝔫 (QuotientGroup.eq.mp h))
    refine (hproj.preimage hp_inj.injOn).subset fun q hq ↦ ?_
    change quadRamTestProj F d 𝔫 ψ φ (QuotientGroup.mk (s := quadRamCore F d 𝔫) q.out).out ≠ 0
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) q.out
    rw [hk₀, (isGL2TestFn_quadRamTestProj F ψ hφ).2.1 k₀.1 k₀.2]
    intro h0
    apply hq
    simp [detTwistTestFn, h0]

end TestFunctions

end Lib.HilbertGalois
