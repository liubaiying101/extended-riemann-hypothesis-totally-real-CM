module

public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
public import Lib.Shimura.Deformation.TangentBound
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
lemma carayol_hasSpanningCoords_comp {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k₀ k : Type} [Field k₀] [Field k] (ι : k₀ →+* k)
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k₀))}
    (hrig : CarayolHasSpanningCoords x₀) :
    CarayolHasSpanningCoords (X := X) (New.specMap ι ≫ x₀) := by
  intro B _ _ _ φ
  have h := hrig B (φ.comp ι)
  have hy : New.specMap (φ.comp ι) ≫ x₀ = New.specMap φ ≫ New.specMap ι ≫ x₀ := by
    rw [New.specMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have h_span_congr : ∀ {y₁ y₂ : CarayolThetaObject X (Spec (CommRingCat.of B))}
      (_ : y₁ = y₂) (p₁ : (X.lineBundle.pull y₁.toFamily.left).IsLinearSystem)
      (p₂ : (X.lineBundle.pull y₂.toFamily.left).IsLinearSystem),
      Submodule.span B (Set.range (New.Variety.coordSection (L := X.lineBundle.pull y₁.toFamily.left) p₁)) = ⊤ ↔
        Submodule.span B (Set.range (New.Variety.coordSection (L := X.lineBundle.pull y₂.toFamily.left) p₂)) = ⊤ := by
    rintro y _ rfl p₁ p₂; rfl
  refine ⟨?_, ?_⟩
  · rw [← hy]; exact h.1
  · rw [← h_span_congr hy _ _]; exact h.2

omit [NumberField.IsTotallyReal F] in
lemma carayol_exists_point_lift {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (M →ₗ[k] k))))}
    (hp : New.Variety.sqZeroReduction k (M →ₗ[k] k) ≫ x = x₀)
    {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : New.specOver k C ⟶ x₀.groupScheme) :
    ∃ Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
        x.groupScheme,
      New.Variety.TangentBound.toSqZeroSpec C ≫ Z =
        (carayol_isGroupBaseChange_pullbackMap hp).pointEquiv y := by
  let y' : (Over.map (New.Variety.sqZeroReduction k (M →ₗ[k] k))).obj (New.specOver k C) ⟶
      x.groupScheme :=
    (carayol_isGroupBaseChange_pullbackMap hp).pointEquiv y
  have hsmooth : SmoothOfRelativeDimension (carayolAbelianDim F) x.groupScheme.hom :=
    MorphismProperty.of_isPullback x.isGroupBaseChange.isPullback X.relative_dim
  obtain ⟨V, z, h_mem, h_chart⟩ :=
    New.exists_isEtaleChart (y'.left (IsLocalRing.closedPoint C)) hsmooth
  obtain ⟨Z, ⟨hZ_red, -⟩, -⟩ := h_chart
    (t := New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
    y'.left (TrivSqZeroExt.inl ∘ _)
    (New.landsIn_iff_mem.mpr h_mem)
    ((Over.w y').trans (New.Variety.TangentBound.toSqZeroSpec C).w.symm)
    rfl
  exact ⟨Z, Over.OverMorphism.ext hZ_red⟩

lemma carayol_baseChange_fin2_algCl {R : Type} [CommRing R]
    {M : Over (Spec (CommRingCat.of R))}
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    {T : ModuleCat (ResidueField v.valuationSubring)}
    (h_gt : ¬ Module.finrank (ResidueField v.valuationSubring) T ≤ 1)
    (τ : Spec (CommRingCat.of (TrivSqZeroExt (ResidueField v.valuationSubring)
      (Module.Dual (ResidueField v.valuationSubring) T))) ⟶ M.left)
    (hred : New.Variety.sqZeroReduction (ResidueField v.valuationSubring)
      (Module.Dual (ResidueField v.valuationSubring) T) ≫ τ =
        New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
    (hover : τ ≫ M.hom =
      New.specMap (algebraMap (ResidueField v.valuationSubring)
        (TrivSqZeroExt (ResidueField v.valuationSubring)
          (Module.Dual (ResidueField v.valuationSubring) T))) ≫
        (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α) ≫ M.hom)
    (hinj : ∀ l : T,
      New.specMap (TrivSqZeroExt.map (Module.Dual.eval (ResidueField v.valuationSubring) T l)).toRingHom ≫ τ =
        New.specMap (algebraMap (ResidueField v.valuationSubring)
          (TrivSqZeroExt (ResidueField v.valuationSubring) (ResidueField v.valuationSubring))) ≫
          (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α) →
      l = 0) :
    let k₀ := IsLocalRing.ResidueField v.valuationSubring
    let k := AlgebraicClosure k₀
    let x₀_k : Spec (CommRingCat.of k) ⟶ M.left :=
      New.specMap (algebraMap k₀ k) ≫ (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
    ∃ τ_k : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ⟶ M.left,
      New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) ≫ τ_k = x₀_k ∧
      τ_k ≫ M.hom =
        New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ≫ x₀_k ≫ M.hom ∧
      (∀ l : Fin 2 → k,
        New.specMap (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l)).toRingHom ≫ τ_k =
          New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀_k →
        l = 0) := by
  intro k₀ k x₀_k
  have hfin : Module.Finite k₀ T := by
    by_contra h_inf
    exact h_gt (by rw [Module.finrank_of_infinite_dimensional h_inf]; exact Nat.zero_le _)
  have h2_le : 2 ≤ Module.finrank k₀ T := by dsimp only [k₀] at *; omega
  have _ : Module.Free k₀ T := Module.Free.of_divisionRing k₀ T
  let bT := Module.finBasis k₀ T
  let v₀ : T := bT ⟨0, by omega⟩
  let v₁ : T := bT ⟨1, by omega⟩
  have hv_li : ∀ c₀ c₁ : k₀, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ h
    have hc : ∑ i : Fin (Module.finrank k₀ T),
        (if i = ⟨0, by omega⟩ then c₀ else if i = ⟨1, by omega⟩ then c₁ else 0) • bT i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have h1_mem : (⟨1, by omega⟩ : Fin (Module.finrank k₀ T)) ∈
          Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have hrest : ∑ x ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          (if x = ⟨0, by omega⟩ then c₀ else if x = ⟨1, by omega⟩ then c₁ else 0) • bT x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 := (Finset.mem_erase.mp hx).1
          have hx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx0, hx1]
      simp only [ite_smul, zero_smul] at hrest
      simp [v₀, v₁, hrest, h]
    have h0 := Fintype.linearIndependent_iff.mp bT.linearIndependent _ hc ⟨0, by omega⟩
    have h1 := Fintype.linearIndependent_iff.mp bT.linearIndependent _ hc ⟨1, by omega⟩
    simp only [Fin.ext_iff, one_ne_zero, ↓reduceIte] at h0 h1
    exact ⟨h0, h1⟩
  let ι_k : k₀ →+* k := algebraMap k₀ k
  let mkDual (x : TrivSqZeroExt k₀ (Module.Dual k₀ T)) : Module.Dual k (Fin 2 → k) :=
    { toFun := fun f ↦ ι_k (x.snd v₀) * f 0 + ι_k (x.snd v₁) * f 1
      map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let ψ_τ : TrivSqZeroExt k₀ (Module.Dual k₀ T) →+*
      TrivSqZeroExt k (Module.Dual k (Fin 2 → k)) :=
    { toFun := fun x ↦ TrivSqZeroExt.inl (ι_k x.fst) + TrivSqZeroExt.inr (mkDual x)
      map_one' := by
        apply TrivSqZeroExt.ext (by simp)
        apply LinearMap.ext; intro f; simp [mkDual]
      map_mul' := fun x y ↦ by
        apply TrivSqZeroExt.ext (by simp)
        apply LinearMap.ext; intro f
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_inl, zero_add,
          TrivSqZeroExt.snd_inr, LinearMap.add_apply, mkDual, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, smul_eq_mul, op_smul_eq_smul, map_add, map_mul]
        ring
      map_zero' := by
        apply TrivSqZeroExt.ext (by simp)
        apply LinearMap.ext; intro f; simp [mkDual]
      map_add' := fun x y ↦ by
        apply TrivSqZeroExt.ext (by simp)
        apply LinearMap.ext; intro f
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
          LinearMap.add_apply, mkDual, LinearMap.coe_mk, AddHom.coe_mk, map_add]
        ring }
  let τ_k : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ⟶ M.left :=
    New.specMap ψ_τ ≫ τ
  refine ⟨τ_k, ?_, ?_, ?_⟩
  · have h_comm : New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) ≫ New.specMap ψ_τ =
        New.specMap ι_k ≫ New.Variety.sqZeroReduction k₀ (Module.Dual k₀ T) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext x; simp [ψ_τ]
    rw [← Category.assoc, h_comm, Category.assoc, hred]
  · have h_comm : τ_k ≫ M.hom = New.specMap ψ_τ ≫ (τ ≫ M.hom) := Category.assoc _ _ _
    rw [h_comm, hover, ← Category.assoc, ← Category.assoc]
    have h_mid : New.specMap ψ_τ ≫ New.specMap (algebraMap k₀ (TrivSqZeroExt k₀ (Module.Dual k₀ T))) =
        New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ≫ New.specMap ι_k := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext x <;> simp [ψ_τ, ι_k, mkDual, TrivSqZeroExt.algebraMap_eq_inl]
    rw [h_mid]
    simp only [x₀_k, Category.assoc]
  · let x₀_pt := α (IsLocalRing.closedPoint v.valuationSubring)
    obtain ⟨C_U, j_U, hj_open, hj_mem, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (x := x₀_pt) (U := (⊤ : M.left.Opens)) trivial
    let U : M.left.Opens := j_U.opensRange
    have hx₀_mem : (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
        (IsLocalRing.closedPoint k₀) ∈ U := by
      have h1 : (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
          (IsLocalRing.closedPoint k₀) = x₀_pt := by
        change α (New.specMap (IsLocalRing.residue v.valuationSubring) (IsLocalRing.closedPoint k₀)) = x₀_pt
        have h_cp : New.specMap (IsLocalRing.residue v.valuationSubring) (IsLocalRing.closedPoint k₀) =
            IsLocalRing.closedPoint v.valuationSubring := PrimeSpectrum.ext <| by
          change Ideal.comap (IsLocalRing.residue v.valuationSubring) (IsLocalRing.maximalIdeal k₀) =
            IsLocalRing.maximalIdeal v.valuationSubring
          have hmax_k0 : IsLocalRing.maximalIdeal k₀ = ⊥ :=
            ((Ideal.bot_isMaximal : (⊥ : Ideal k₀).IsMaximal).eq_of_le
              (IsLocalRing.maximalIdeal.isMaximal k₀).ne_top bot_le).symm
          rw [hmax_k0]; exact IsLocalRing.ker_residue
        rw [h_cp]
      rw [h1]
      exact hj_mem
    let x₀_scheme := New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α
    have hx₀_lands : Set.range x₀_scheme ⊆ Set.range j_U := by
      rintro _ ⟨p, rfl⟩
      rw [show p = IsLocalRing.closedPoint k₀ from Subsingleton.elim _ _]
      exact hx₀_mem
    have hτ_lands : Set.range τ ⊆ Set.range j_U := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨q, rfl⟩ := New.isSqZeroExt_fstHom.surjective_specMap.surj p
      change (New.Variety.sqZeroReduction k₀ (Module.Dual k₀ T) ≫ τ) q ∈ Set.range j_U
      rw [hred]
      exact hx₀_lands ⟨q, rfl⟩
    let τ_lift := IsOpenImmersion.lift j_U τ hτ_lands
    let x₀_lift := IsOpenImmersion.lift j_U x₀_scheme hx₀_lands
    let φ_τ : C_U →+* TrivSqZeroExt k₀ (Module.Dual k₀ T) := (Spec.preimage τ_lift).hom
    let φ_x₀ : C_U →+* k₀ := (Spec.preimage x₀_lift).hom
    have h_red_ring : (TrivSqZeroExt.fstHom k₀ k₀ (Module.Dual k₀ T)).toRingHom.comp φ_τ = φ_x₀ := by
      have h1 : New.Variety.sqZeroReduction k₀ (Module.Dual k₀ T) ≫ τ_lift = x₀_lift := by
        rw [← cancel_mono j_U, Category.assoc, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac, hred]
      have h2 := congrArg Spec.preimage h1
      rw [Spec.preimage_comp, Spec.preimage_map] at h2
      exact congrArg CommRingCat.Hom.hom h2
    let f₀ : C_U → k₀ := fun a ↦ (φ_τ a).snd v₀
    let f₁ : C_U → k₀ := fun a ↦ (φ_τ a).snd v₁
    have h_li_fn : ∀ c₀ c₁ : k₀, (∀ a : C_U, c₀ * f₀ a + c₁ * f₁ a = 0) → c₀ = 0 ∧ c₁ = 0 := by
      intro c₀ c₁ h_all
      have hinj_app := hinj (c₀ • v₀ + c₁ • v₁) <| by
        change New.specMap _ ≫ τ = New.specMap _ ≫ x₀_scheme
        rw [← IsOpenImmersion.lift_fac j_U τ hτ_lands,
          ← IsOpenImmersion.lift_fac j_U x₀_scheme hx₀_lands,
          ← Category.assoc, ← Category.assoc]
        congr 1
        have hτ_pre : IsOpenImmersion.lift j_U τ hτ_lands = Spec.map (Spec.preimage τ_lift) :=
          (Spec.map_preimage τ_lift).symm
        have hx₀_pre : IsOpenImmersion.lift j_U x₀_scheme hx₀_lands = Spec.map (Spec.preimage x₀_lift) :=
          (Spec.map_preimage x₀_lift).symm
        rw [hτ_pre, hx₀_pre, New.specMap, New.specMap, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext a
        · simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            TrivSqZeroExt.fst_map, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
          exact RingHom.congr_fun h_red_ring a
        · simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom, TrivSqZeroExt.snd_map,
            map_add, map_smul, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
          exact h_all a
      exact hv_li c₀ c₁ hinj_app
    intro l hl
    have h_all_k : ∀ a : C_U, l 0 * ι_k (f₀ a) + l 1 * ι_k (f₁ a) = 0 := by
      intro a
      have hl' : New.specMap (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l)).toRingHom ≫
          New.specMap ψ_τ ≫ τ_lift =
          New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ New.specMap ι_k ≫ x₀_lift := by
        rw [← cancel_mono j_U]
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          IsOpenImmersion.lift_fac j_U τ hτ_lands,
          IsOpenImmersion.lift_fac j_U x₀_scheme hx₀_lands]
        exact hl
      have h1 : Spec.map (Spec.preimage τ_lift ≫ CommRingCat.ofHom ψ_τ ≫
          CommRingCat.ofHom (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l)).toRingHom) =
          Spec.map (Spec.preimage x₀_lift ≫ CommRingCat.ofHom ι_k ≫
            CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) := by
        rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, Spec.map_comp,
          Spec.map_preimage, Spec.map_preimage]
        simpa only [New.specMap, Category.assoc] using hl'
      have h2 := congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom (Spec.map_injective h1) a)
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom, ψ_τ, mkDual, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        TrivSqZeroExt.snd_map, Module.Dual.eval_apply, LinearMap.coe_mk, AddHom.coe_mk,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        zero_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.algebraMap_eq_inl] at h2
      change ι_k (f₀ a) * l 0 + ι_k (f₁ a) * l 1 = 0 at h2
      linear_combination h2
    have hf₀_ne : ∃ a₀ : C_U, f₀ a₀ ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have h1 := h_li_fn 1 0 fun a ↦ by simp [h_all a]
      exact one_ne_zero h1.1
    obtain ⟨a₀, ha₀⟩ := hf₀_ne
    have hf₁_indep : ∃ a₁ : C_U, f₀ a₀ * f₁ a₁ - f₁ a₀ * f₀ a₁ ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have h1 := h_li_fn (-f₁ a₀) (f₀ a₀) fun a ↦ by linear_combination h_all a
      exact ha₀ h1.2
    obtain ⟨a₁, hdet⟩ := hf₁_indep
    have hdet_k : ι_k (f₀ a₀) * ι_k (f₁ a₁) - ι_k (f₁ a₀) * ι_k (f₀ a₁) ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact (map_ne_zero_iff ι_k ι_k.injective).mpr hdet
    have h0' := h_all_k a₀
    have h1' := h_all_k a₁
    have hl0 : l 0 = 0 := by
      apply mul_right_cancel₀ hdet_k
      linear_combination (ι_k (f₁ a₁)) * h0' - (ι_k (f₁ a₀)) * h1'
    have hl1 : l 1 = 0 := by
      apply mul_right_cancel₀ hdet_k
      linear_combination -(ι_k (f₀ a₁)) * h0' + (ι_k (f₀ a₀)) * h1'
    ext i; fin_cases i <;> assumption


end Lib.HilbertGalois.Carayol
