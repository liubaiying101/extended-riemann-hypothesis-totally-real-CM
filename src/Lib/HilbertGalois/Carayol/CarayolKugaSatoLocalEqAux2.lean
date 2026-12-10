module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqLie
public import Lib.Shimura.CongruenceRelation.KernelReduction
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Carayol Morita Local-Equation Aux 2: `CarayolMoritaLocalEq` & Nonzero Reduction Kernel

1. `CarayolMoritaLocalEq` & `carayol_exists_isLocalEquation_pow_sectionCount`: local equation
   `t ^ sectionCount` with general endomorphism `υ : A ⟶ A` compatible with `υ_M : M → M`.
2. `carayol_morita_exists_nonzero_reduction_kernel_on_arc`: proves `∃ j ≠ 0` such that
   `torsionPt (σ j)` reduces to `0` over `k`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
  TrivSqZeroExt AddMonObj
open scoped NumberField Matrix DualNumber

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalEquation

/-- Generalized Morita local equation `f : B` at `z : Spec B ⟶ A` for sections `c : J → M`,
allowing any additive endomorphism `υ : A ⟶ A` compatible with `υ_M : M → M`. -/
structure CarayolMoritaLocalEq {V : Type} [CommRing V] {A : Over (Spec (CommRingCat.of V))}
    [New.AddObj A] {M : Type} (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ A))
    {J : Type} (c : J → M) {B : Type} [CommRing B]
    {s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of V)}
    (z : Over.mk s ⟶ A) (f : B) : Prop where
  map_eq_zero : ∀ {A' : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A']
    (ψ : A ⟶ A') [New.IsIsogeny ψ]
    (υ : A ⟶ A) [New.IsAdditive υ] {υ_M : M → M},
    (∀ m : M, torsionPt m ≫ υ = torsionPt (υ_M m)) →
    ∀ {u : Over.mk s ⟶ A}, u ≫ υ = z →
    (∀ m : M, torsionPt m ≫ ψ = 0 → υ_M m ∈ Set.range c) →
    ∀ {B' : Type} [CommRing B'] {G : B →+* B'}, New.Variety.VanishesAlong (u ≫ ψ) G → G f = 0
  vanishesAlong : ∀ {A' : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A']
    (ψ : A ⟶ A') [New.IsIsogeny ψ],
    (∀ i : J, torsionPt (c i) ≫ ψ = 0) →
    ∀ {B' : Type} [CommRing B'] {G : B →+* B'}, G f = 0 →
    New.Variety.VanishesAlong (z ≫ ψ) G

omit [NumberField.IsTotallyReal F] in
/-- **Morita Local Equation `t ^ sectionCount`** (Carayol port of `KernelReduction.lean:700-769`). -/
theorem carayol_exists_isLocalEquation_pow_sectionCount {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {V k : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field k]
    {π : V →+* k} [Algebra V k] (hπ_alg : algebraMap V k = π)
    {A : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {quatAct : 𝒪.carrier → (A ⟶ A)} {q₁₁ : 𝒪.carrier}
    (hquat_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q₁₁))
    {ρ : 𝓞 (cmCompositum F d) →+* k} {b : ℤ}
    {L : k →+ (New.specOver V (TrivSqZeroExt k k) ⟶ A)}
    (hL : CarayolMoritaIsLieLine quatAct q₁₁ ρ b L)
    {d₀ : 𝓞 (cmCompositum F d)} (hd₀ : ρ d₀ = 0)
    (hcop : IsCoprime d₀ (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {I : Ideal (𝓞 F)} (hI : ∀ a ∈ I, ρ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    {S₁ : Type} [CommRing S₁] [Algebra V S₁] [Module.Finite V S₁] [Module.Flat V S₁]
    (ι₁ : New.specOver V S₁ ⟶ A) [IsClosedImmersion ι₁.left]
    (hι₁_univ : ∀ ⦃W : Over (Spec (CommRingCat.of V))⦄ (w : W ⟶ A),
      (∃ u : W ⟶ New.specOver V S₁, u ≫ ι₁ = w) ↔
      d₀ • w = 0 ∧ (∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • w = 0) ∧
      w ≫ quatAct q₁₁ = w)
    {M : Type} (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ A))
    (htors_inj : Function.Injective torsionPt)
    (h_cartier : ∀ {A' : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A']
      (ψ : A ⟶ A') [New.IsIsogeny ψ] (φ : A ⟶ A) [New.IsAdditive φ]
      {Z : Scheme} {i : Z ⟶ A.left} [IsClosedImmersion i],
      (∀ m : M, torsionPt m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of V) ⟶ Z, l ≫ i = (torsionPt m ≫ φ).left) →
      ∀ {W : Over (Spec (CommRingCat.of V))} (w : W ⟶ A), w ≫ ψ = 0 →
        ∃ l : W.left ⟶ Z, l ≫ i = (w ≫ φ).left)
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B]
    (z : (Over.map (New.specMap π)).obj (New.specOver k B) ⟶ A)
    (hz_d : d₀ • z = 0) (hz_I : ∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • z = 0)
    (hz_q : z ≫ quatAct q₁₁ = z) (π_B : B →ₐ[k] k) :
    ∃ t : B, π_B t = 0 ∧
      ∀ ⦃J : Type⦄ (c : J → M), c.Injective →
        (∀ i : J, d₀ • torsionPt (c i) = 0 ∧
          (∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • torsionPt (c i) = 0) ∧
          torsionPt (c i) ≫ quatAct q₁₁ = torsionPt (c i)) →
        CarayolMoritaLocalEq torsionPt c z
          (t ^ Nat.card {i : J // toUnit ((Over.map (New.specMap π)).obj (New.specOver k k)) ≫
            torsionPt (c i) = (Over.map (New.specMap π)).map (New.specOver.map π_B) ≫ z}) := by
  have hι₁_props := (hι₁_univ ι₁).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨z', rfl⟩ := (hι₁_univ z).mpr ⟨hz_d, hz_I, hz_q⟩
  obtain ⟨γ, hγ, hz'⟩ : ∃ γ : CommRingCat.of S₁ ⟶ CommRingCat.of B,
      (∀ a : V, γ.hom (algebraMap V S₁ a) = algebraMap k B (π a)) ∧ z'.left = Spec.map γ := by
    simpa [Spec.map_surjective.exists, Over.OverMorphism.ext_iff, ← Spec.map_comp, Spec.map_inj,
      CommRingCat.hom_ext_iff, RingHom.ext_iff] using Over.homMk_surjective z'
  let o : S₁ →ₐ[V] k := ⟨π_B.toRingHom.comp γ.hom, fun a ↦ by simp [hγ, hπ_alg]⟩
  obtain ⟨T, hT⟩ := hL.exists_detects_tangent hquat_lin hd₀ hcop hI ι₁
    hι₁_props.1 hι₁_props.2.1 hι₁_props.2.2 (fun W w hd hIw hq ↦ (hι₁_univ w).mpr ⟨hd, hIw, hq⟩) o
  let t : B := algebraMap k B (o T) - γ.hom T
  refine ⟨t, by simp [t, o], fun J c c_inj c_mem ↦ ?_⟩
  have h_sec (i : J) : ∃ θ : S₁ →ₐ[V] V, Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ ι₁.left = (torsionPt (c i)).left := by
    obtain ⟨θ, hθ⟩ : ∃ θ : S₁ →ₐ[V] V, New.specOver.map θ ≫ ι₁ = toUnit (New.specOver V V) ≫ torsionPt (c i) :=
      New.specOver.map_bijective.surjective.exists.mp <| (hι₁_univ _).mpr
        ⟨by rw [← New.ModuleObj.comp_smul, (c_mem i).1, AddMonObj.comp_zero],
         fun a ha ↦ by rw [← New.ModuleObj.comp_smul, (c_mem i).2.1 a ha, AddMonObj.comp_zero],
         by rw [Category.assoc, (c_mem i).2.2]⟩
    exact ⟨θ, by simpa [New.specOver.map, Over.OverMorphism.ext_iff] using hθ⟩
  choose θ hθ using h_sec
  have θ_inj : θ.Injective := fun i j hij ↦ c_inj (htors_inj (Over.OverMorphism.ext (by rw [← hθ i, ← hθ j, hij])))
  have _ : Module.Free V S₁ := Module.free_of_flat_of_isLocalRing
  have _ : Finite J := Finite.of_injective θ θ_inj
  have h_count : Nat.card {i : J // toUnit ((Over.map (New.specMap π)).obj (New.specOver k k)) ≫
        torsionPt (c i) = (Over.map (New.specMap π)).map (New.specOver.map π_B) ≫ z' ≫ ι₁} =
      Nat.card {i : J // ∀ a : S₁, algebraMap V k (θ i a) = o a} := by
    simp [o, hπ_alg, ← hθ, hz', New.specOver.map, Over.OverMorphism.ext_iff, ← Spec.map_comp_assoc,
      cancel_mono, Spec.map_inj, CommRingCat.hom_ext_iff, RingHom.ext_iff, -Spec.map_comp]
  rw [h_count]
  have hπB_local : IsLocalHom π_B.toRingHom := IsLocalHom.of_surjective _ fun r : k ↦ ⟨algebraMap k B r, π_B.commutes r⟩
  have γ_unit (a : S₁) (ha : o a ≠ 0) : IsUnit (γ.hom a) := hπB_local.map_nonunit (γ.hom a) ha.isUnit
  have γ_t (i : J) (hi : ∀ a : S₁, algebraMap V k (θ i a) = o a) : γ.hom (algebraMap V S₁ (θ i T) - T) = t := by
    simp [t, hγ, ← hπ_alg, hi]
  refine ⟨fun {A'} _ ψ _ υ _ {υ_M} hυ_pt {u} hu h_into {B'} _ G h_van ↦ ?_,
    fun {A'} _ ψ _ hψ {B'} _ G h_pow ↦ ?_⟩
  · obtain ⟨F_s, hF_zero, hF_dvd⟩ :=
      New.Variety.exists_dvd_pow_card_of_sections θ γ_unit fun i hi ↦ (γ_t i hi).dvd
    let IF : Ideal S₁ := Ideal.span {F_s}
    have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk IF))) :=
      IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S₁) IF
    have h_fac (m : M) (hm : torsionPt m ≫ ψ = 0) :
        ∃ l : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of (S₁ ⧸ IF)),
          l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk IF)) ≫ ι₁.left = (torsionPt m ≫ υ).left := by
      obtain ⟨i, hi⟩ := h_into m hm
      have h_le : IF ≤ RingHom.ker (θ i : S₁ →+* V) := by simpa [IF] using hF_zero i
      obtain ⟨l, hl⟩ := New.Variety.le_ker_iff_factors.mp h_le
      change l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk IF)) =
        Spec.map (CommRingCat.ofHom (θ i).toRingHom) at hl
      exact ⟨l, by rw [← Category.assoc, hl, hθ i, hi, hυ_pt m]⟩
    let g_hom : Over.mk (New.specMap G ≫ ((Over.map (New.specMap π)).obj (New.specOver k B)).hom) ⟶
        (Over.map (New.specMap π)).obj (New.specOver k B) := Over.homMk (New.specMap G) rfl
    have h_ker : (g_hom ≫ u) ≫ ψ = 0 := (Category.assoc _ _ _).trans h_van
    obtain ⟨l, hl⟩ := h_cartier ψ υ (i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk IF)) ≫ ι₁.left) h_fac _ h_ker
    have hl' : l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk IF)) ≫ ι₁.left =
        Spec.map (γ ≫ CommRingCat.ofHom G) ≫ ι₁.left := by
      have hu' : (g_hom ≫ u) ≫ υ = g_hom ≫ z' ≫ ι₁ := by rw [Category.assoc, hu]
      simpa [g_hom, hz', hu', New.specMap, ← Spec.map_comp_assoc, -Spec.map_comp] using hl
    have h_kill : IF ≤ RingHom.ker (G.comp γ.hom) :=
      New.Variety.le_ker_iff_factors.mpr ⟨l, (cancel_mono ι₁.left).mp hl'⟩
    have hF_kill : G (γ.hom F_s) = 0 := h_kill (Ideal.mem_span_singleton_self F_s)
    exact zero_dvd_iff.mp (hF_kill.symm.dvd.trans (map_dvd G hF_dvd))
  · obtain ⟨I_k, -, hI_k⟩ := New.Variety.exists_ideal_le_ker_iff_factors ζ[A'].left (ι₁ ≫ ψ).left
    have h_le (i : J) : I_k ≤ RingHom.ker (θ i : S₁ →+* V) := by
      simpa [hI_k, ← hθ, New.Variety.eq_zero_iff_factors_zero_section] using hψ i
    have h_kill : I_k ≤ RingHom.ker (G.comp γ.hom) := fun a ha ↦ by
      let _ := Fintype.ofFinite {i : J // ∀ a : S₁, algebraMap V k (θ i a) = o a}
      have h_dvd : t ^ Nat.card {i : J // ∀ a : S₁, algebraMap V k (θ i a) = o a} ∣ γ.hom a := by
        rw [Nat.card_eq_fintype_card]
        exact New.Variety.pow_card_dvd_of_sections hT (θ_inj.comp Subtype.val_injective) Subtype.prop γ_unit
          (fun i ↦ (γ_t i.val i.property).symm.dvd) Finset.univ a fun i _ ↦ h_le i.val ha
      exact zero_dvd_iff.mp (h_pow.symm.dvd.trans (map_dvd G h_dvd))
    simpa [New.Variety.VanishesAlong, New.Variety.eq_zero_iff_factors_zero_section, hz'] using (hI_k _).mp h_kill

omit [NumberField.IsTotallyReal F] in
/-- **Nonzero Reduction Kernel on `e₁₁ A[wE]`**: applying `carayol_exists_isLocalEquation_pow_sectionCount`
at the nonzero tangent vector `L 1` shows that some nonzero `j : J` has
`torsionPt (σ j)` reducing to `0` over `k`. -/
theorem carayol_morita_exists_nonzero_reduction_kernel_on_arc {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {V k : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field k]
    {π : V →+* k} [Algebra V k] (hπ_alg : algebraMap V k = π)
    {A : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {quatAct : 𝒪.carrier → (A ⟶ A)} {q₁₁ : 𝒪.carrier}
    (hquat_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q₁₁))
    {ρ : 𝓞 (cmCompositum F d) →+* k} {b : ℤ}
    {L : k →+ (New.specOver V (TrivSqZeroExt k k) ⟶ A)}
    (hL : CarayolMoritaIsLieLine quatAct q₁₁ ρ b L)
    {d₀ : 𝓞 (cmCompositum F d)} (hd₀ : ρ d₀ = 0)
    (hcop : IsCoprime d₀ (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {I : Ideal (𝓞 F)} (hI : ∀ a ∈ I, ρ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    {S₁ : Type} [CommRing S₁] [Algebra V S₁] [Module.Finite V S₁] [Module.Flat V S₁]
    (ι₁ : New.specOver V S₁ ⟶ A) [IsClosedImmersion ι₁.left]
    (hι₁_univ : ∀ ⦃W : Over (Spec (CommRingCat.of V))⦄ (w : W ⟶ A),
      (∃ u : W ⟶ New.specOver V S₁, u ≫ ι₁ = w) ↔
      d₀ • w = 0 ∧ (∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • w = 0) ∧
      w ≫ quatAct q₁₁ = w)
    {M : Type} [Zero M] (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ A))
    (htors_zero : torsionPt 0 = 0) (htors_inj : Function.Injective torsionPt)
    (h_cartier : ∀ {A' : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A']
      (ψ : A ⟶ A') [New.IsIsogeny ψ] (φ : A ⟶ A) [New.IsAdditive φ]
      {Z : Scheme} {i : Z ⟶ A.left} [IsClosedImmersion i],
      (∀ m : M, torsionPt m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of V) ⟶ Z, l ≫ i = (torsionPt m ≫ φ).left) →
      ∀ {W : Over (Spec (CommRingCat.of V))} (w : W ⟶ A), w ≫ ψ = 0 →
        ∃ l : W.left ⟶ Z, l ≫ i = (w ≫ φ).left)
    {c_w e_w : 𝓞 (cmCompositum F d)} (hcw_ρ : ρ c_w = 0) [New.IsIsogeny (c_w • 𝟙 A)]
    (hew_ρ : ρ e_w = 1)
    {J : Type} [Zero J] (σ_pt : J → M) (hσ_zero : σ_pt 0 = 0) (hσ_inj : Function.Injective σ_pt)
    (hσ_mem : ∀ j : J, d₀ • torsionPt (σ_pt j) = 0 ∧
      (∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • torsionPt (σ_pt j) = 0) ∧
      torsionPt (σ_pt j) ≫ quatAct q₁₁ = torsionPt (σ_pt j))
    {υ_M : M → M} (hυ_pt : ∀ m : M, torsionPt m ≫ (e_w • quatAct q₁₁) = torsionPt (υ_M m))
    (hυ_into : ∀ m : M, torsionPt m ≫ (c_w • 𝟙 A) = 0 → υ_M m ∈ Set.range σ_pt) :
    ∃ j : J, j ≠ 0 ∧ toUnit ((Over.map (New.specMap π)).obj (New.specOver k k)) ≫ torsionPt (σ_pt j) = 0 := by
  let iso_k : (Over.map (New.specMap π)).obj (New.specOver k k) ≅ New.specOver V k :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2)
  let iso_B : (Over.map (New.specMap π)).obj (New.specOver k (TrivSqZeroExt k k)) ≅
      New.specOver V (TrivSqZeroExt k k) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext1 r
      simp [IsScalarTower.algebraMap_eq V k (TrivSqZeroExt k k), hπ_alg])
  let z_B : (Over.map (New.specMap π)).obj (New.specOver k (TrivSqZeroExt k k)) ⟶ A :=
    iso_B.hom ≫ L 1
  have hz_d : d₀ • z_B = 0 := by
    dsimp only [z_B]; rw [← New.ModuleObj.comp_smul]
    have h := hL.smul_apply d₀ 1; rw [hd₀, zero_mul, map_zero] at h
    rw [h, AddMonObj.comp_zero]
  have hz_I (a : 𝓞 F) (ha : a ∈ I) : algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • z_B = 0 := by
    dsimp only [z_B]; rw [← New.ModuleObj.comp_smul]
    have h := hL.smul_apply (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) 1; rw [hI a ha, zero_mul, map_zero] at h
    rw [h, AddMonObj.comp_zero]
  have hz_q : z_B ≫ quatAct q₁₁ = z_B := by rw [Category.assoc, hL.quat_q11_apply 1]
  have hz_fst : (Over.map (New.specMap π)).map (New.specOver.map (TrivSqZeroExt.fstHom k k k)) ≫ z_B = 0 := by
    dsimp only [z_B]
    rw [← Category.assoc, show (Over.map (New.specMap π)).map (New.specOver.map (TrivSqZeroExt.fstHom k k k)) ≫ iso_B.hom =
        iso_k.hom ≫ New.specOver.map (TrivSqZeroExt.fstHom V k k) from Over.OverMorphism.ext (by
          change Spec.map _ ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map _; rw [Category.comp_id, Category.id_comp]; rfl),
      Category.assoc, hL.fstHom_comp 1, AddMonObj.comp_zero]
  obtain ⟨t, _, h_loc⟩ := carayol_exists_isLocalEquation_pow_sectionCount hπ_alg hquat_lin hL hd₀ hcop hI ι₁
    hι₁_univ torsionPt htors_inj h_cartier z_B hz_d hz_I hz_q (TrivSqZeroExt.fstHom k k k)
  by_contra h_none
  push Not at h_none
  have h_card : Nat.card {j : J // toUnit ((Over.map (New.specMap π)).obj (New.specOver k k)) ≫ torsionPt (σ_pt j) =
      (Over.map (New.specMap π)).map (New.specOver.map (TrivSqZeroExt.fstHom k k k)) ≫ z_B} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by rw [hz_fst, hσ_zero, htors_zero, AddMonObj.comp_zero]⟩,
      fun ⟨j, hj⟩ ↦ Subtype.ext (by_contra fun hj0 ↦ h_none j hj0 (by rwa [hz_fst] at hj))⟩
  have h_eq := h_loc σ_pt hσ_inj hσ_mem
  rw [h_card, pow_one] at h_eq
  have hz_fix : z_B ≫ (e_w • quatAct q₁₁) = z_B := by
    dsimp only [z_B]
    rw [Category.assoc, New.ModuleObj.comp_smul, hL.quat_q11_apply 1]
    have h := hL.smul_apply e_w 1; rw [hew_ρ, one_mul] at h; rw [h]
  have hz_cw : New.Variety.VanishesAlong (z_B ≫ (c_w • 𝟙 A)) (RingHom.id (TrivSqZeroExt k k)) :=
    (New.Variety.vanishesAlong_iff (𝟙 _) (by simp [New.specMap])).mpr <| by
      dsimp only [z_B]
      rw [Category.id_comp, Category.assoc, New.ModuleObj.comp_smul, Category.comp_id]
      have h := hL.smul_apply c_w 1; rw [hcw_ρ, zero_mul, map_zero] at h
      rw [h, AddMonObj.comp_zero]
  have ht0 : t = 0 := h_eq.map_eq_zero (c_w • 𝟙 A) (e_w • quatAct q₁₁) hυ_pt hz_fix hυ_into hz_cw
  have h_unit := h_loc (fun _ : Unit ↦ (0 : M)) (Function.injective_of_subsingleton _)
    (fun _ ↦ ⟨by rw [htors_zero, smul_zero], fun a _ ↦ by rw [htors_zero, smul_zero], by rw [htors_zero, AddMonObj.zero_comp]⟩)
  have h_card1 : Nat.card {i : Unit // toUnit ((Over.map (New.specMap π)).obj (New.specOver k k)) ≫
        torsionPt ((fun _ : Unit ↦ (0 : M)) i) =
      (Over.map (New.specMap π)).map (New.specOver.map (TrivSqZeroExt.fstHom k k k)) ≫ z_B} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨(), by rw [hz_fst, htors_zero, AddMonObj.comp_zero]⟩, fun ⟨u, _⟩ ↦ Subtype.ext rfl⟩
  rw [h_card1, pow_one] at h_unit
  have h_van := h_unit.vanishesAlong (𝟙 A) (fun _ ↦ by rw [htors_zero, AddMonObj.zero_comp])
    (G := RingHom.id (TrivSqZeroExt k k)) ht0
  rw [New.Variety.vanishesAlong_iff (𝟙 _) (by simp [New.specMap]), Category.id_comp, Category.comp_id] at h_van
  exact hL.apply_one_ne_zero (by
    rw [← Category.id_comp (L 1), ← iso_B.inv_hom_id, Category.assoc]
    exact (congrArg (iso_B.inv ≫ ·) h_van).trans (AddMonObj.comp_zero iso_B.inv))

end LocalEquation

end Lib.HilbertGalois.Carayol
