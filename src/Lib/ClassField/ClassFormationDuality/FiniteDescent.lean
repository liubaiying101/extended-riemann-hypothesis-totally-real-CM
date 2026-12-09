module

public import Lib.ClassField.ClassFormationDuality.BarResolution
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Basic

/-!
# Finite-level class-formation duality and coinflation

Given a refinement `T : LayerRefinement old new` of finite normal layers `V' ◁ V ◁ U` in a class
formation `cf` on `(G, F)`, let `Γ = U/V`, `Γ' = U/V'`, and `N = V/V' = ker(Γ' → Γ)`.

This file constructs:
* `kernelLayer T`: the intermediate normal layer `V' ◁ V` with Galois group `N`;
* `ReciprocityTateModule cf T`: the finite reciprocity module `E(Γ'/N) := V_Γ / N_N(A^{V'})`;
* `AugIdealCoinvariants T`: the `N`-coinvariants `(I_{Γ'})_N` of the augmentation ideal `I_{Γ'}`;
* the coinflation comparison `(V_{Γ'})_N ≃ (V_{Γ'})^N ≃ V_Γ` (BS2 Prop 3.1, DKSW Lemma 5.2);
* the reciprocity identification on coinvariants (DKSW Lemma 5.3);
* the finite duality isomorphism `V_Γ / N_N(A^{V'}) ≃ (I_{Γ'})_N` and the induced equivalence
  `Hom_{ℤ[Γ]}(V_Γ / N_N(A^{V'}), A) ≃ Z¹(Γ', A)` (BS2 Lemma 3.3, DKSW Thm 5.1).

## References

* S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The Brumer–Stark conjecture over `ℤ`*, §5.1
  (Theorem 5.1, Lemmas 5.2–5.3).
* `BS2_selfcontained_lead.md`, §3.1–3.2 (Proposition 3.1, Lemma 3.3).
-/

@[expose] public section

open CategoryTheory Limits Rep TauCeti.ClassFieldTheory

namespace Lib.ClassField.ClassFormationDuality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- Given a refinement `T : LayerRefinement old new` (`V' ≤ V ≤ U` with `V, V' ◁ U`),
the intermediate normal layer `V' ◁ V` has Galois group `V / V'`. -/
noncomputable def kernelLayer {old new : NormalLayer G} (T : LayerRefinement old new) :
    NormalLayer G where
  ground := old.top
  top := new.top
  top_le_ground := T.top_le
  normal := by
    constructor
    intro v hv u
    rw [Subgroup.mem_subgroupOf] at hv ⊢
    have hu : (u : G) ∈ new.ground := T.same_ground ▸ old.top_le_ground u.property
    exact new.conj_mem_top hu hv

@[simp]
theorem kernelLayer_ground {old new : NormalLayer G} (T : LayerRefinement old new) :
    (kernelLayer T).ground = old.top :=
  rfl

@[simp]
theorem kernelLayer_top {old new : NormalLayer G} (T : LayerRefinement old new) :
    (kernelLayer T).top = new.top :=
  rfl

/-- The image of the norm subgroup `N_{V/V'}(A^{V'}) ≤ A^V` inside the Tate splitting module
`V_{old}` under `tateSplittingIncl cf old`. -/
noncomputable def normSubmoduleInSplitting (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    Submodule ℤ (tateSplittingModule cf old).V :=
  Submodule.map (tateSplittingIncl cf old).hom.toLinearMap ((kernelLayer T).normSubgroup F)

/-- The finite reciprocity Tate module `E(Γ'/N) := V_{old} ⧸ N_{V/V'}(A^{V'})` (DKSW §5.1,
BS2 (3.1)/(3.3)). -/
noncomputable abbrev ReciprocityTateModule (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) : Type :=
  (tateSplittingModule cf old).V ⧸ normSubmoduleInSplitting cf T

/-- The canonical quotient projection `V_{old} → E(Γ'/N)`. -/
noncomputable def reciprocityTateMk (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    (tateSplittingModule cf old).V →+ ReciprocityTateModule cf T :=
  (normSubmoduleInSplitting cf T).mkQ.toAddMonoidHom

/-- The projection `E(Γ'/N) → I_{old}` induced by `tateSplittingProj cf old` (which kills `A^V`,
hence kills `N_{V/V'}(A^{V'})`). -/
noncomputable def reciprocityTateToAug (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    ReciprocityTateModule cf T →+ (Rep.augmentationIdeal ℤ old.Gal).V :=
  (Submodule.liftQ (normSubmoduleInSplitting cf T) (tateSplittingProj cf old).hom.toLinearMap <| by
    rintro _ ⟨x, _, rfl⟩
    rw [LinearMap.mem_ker]
    exact ConcreteCategory.congr_hom (tateSplittingIncl_comp_proj cf old) x).toAddMonoidHom

/-- The inclusion `A^V / N_{V/V'}(A^{V'}) → E(Γ'/N)` from the norm quotient of `kernelLayer T`
into the finite reciprocity module. -/
noncomputable def normQuotientToReciprocityTate (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    (kernelLayer T).NormQuotient F →+ ReciprocityTateModule cf T :=
  (Submodule.mapQ ((kernelLayer T).normSubgroup F) (normSubmoduleInSplitting cf T)
    (tateSplittingIncl cf old).hom.toLinearMap
    (Submodule.le_comap_map _ _)).toAddMonoidHom

/-- The norm subgroup `N_{V/V'}(A^{V'})` inside `V_{old}` is stable under the `old.Gal`-action. -/
theorem rho_mem_normSubmoduleInSplitting (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (g : old.Gal)
    {x : (tateSplittingModule cf old).V} (hx : x ∈ normSubmoduleInSplitting cf T) :
    (tateSplittingModule cf old).ρ g x ∈ normSubmoduleInSplitting cf T := by
  rcases hx with ⟨y, hy, rfl⟩; obtain ⟨z, hz⟩ := (NormalLayer.mem_normSubgroup (kernelLayer T) F).1 hy
  change (tateSplittingModule cf old).ρ g ((tateSplittingIncl cf old).hom y) ∈ _; rw [← Rep.hom_comm_apply]; refine Submodule.mem_map_of_mem ?_
  induction g using QuotientGroup.induction_on with | H u =>
  have hu : (u : G) ∈ new.ground := T.same_ground ▸ u.property
  let conjTop : old.top ≃* old.top := { toFun := fun v => ⟨(u : G) * v * (u : G)⁻¹, old.conj_mem_top u.property v.property⟩, invFun := fun v => ⟨(u : G)⁻¹ * v * u, by simpa using old.conj_mem_top (old.ground.toSubgroup.inv_mem u.property) v.property⟩, left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group), map_mul' := fun a b => Subtype.ext (by change (u : G) * ((a : G) * (b : G)) * (u : G)⁻¹ = ((u : G) * (a : G) * (u : G)⁻¹) * ((u : G) * (b : G) * (u : G)⁻¹); group) }
  have hmap : Subgroup.map conjTop.toMonoidHom (kernelLayer T).relativeTop = (kernelLayer T).relativeTop := Subgroup.ext fun v => ⟨fun ⟨_, hw, h⟩ => h ▸ Subgroup.mem_subgroupOf.2 (new.conj_mem_top hu (Subgroup.mem_subgroupOf.1 hw)), fun hv => ⟨conjTop.symm v, Subgroup.mem_subgroupOf.2 <| by simpa [conjTop] using new.conj_mem_top (new.ground.toSubgroup.inv_mem hu) (Subgroup.mem_subgroupOf.1 hv), conjTop.apply_symm_apply v⟩⟩
  refine (NormalLayer.mem_normSubgroup (kernelLayer T) F).2 ⟨⟨F.toRep.ρ (u : G) z, new.level_top_le_comap F ⟨u, hu⟩ z.property⟩, ?_⟩
  rw [← hz]; ext; erw [NormalLayer.rep_ρ_mk_apply_coe]; rw [NormalLayer.norm_apply_coe, NormalLayer.norm_apply_coe, map_sum]
  refine (Fintype.sum_equiv (QuotientGroup.congr (kernelLayer T).relativeTop (kernelLayer T).relativeTop conjTop hmap).toEquiv _ _ fun γ => ?_).symm; induction γ using QuotientGroup.induction_on with | H v =>
  rw [NormalLayer.rep_ρ_mk_apply_coe]; erw [NormalLayer.rep_ρ_mk_apply_coe]; have hmul (a b : G) (w : F.toRep.V) : F.toRep.ρ a (F.toRep.ρ b w) = F.toRep.ρ (a * b) w := (congrArg (· w) (F.toRep.ρ.map_mul a b)).symm
  change F.toRep.ρ (u : G) (F.toRep.ρ (v : G) z) = F.toRep.ρ ((u : G) * (v : G) * (u : G)⁻¹) (F.toRep.ρ (u : G) z); rw [hmul, hmul]; congr 2; group

/-- The `old.Gal`-action on `ReciprocityTateModule cf T` descended from `tateSplittingModule cf old`. -/
noncomputable def reciprocityTateAction (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    Representation ℤ old.Gal
      ((tateSplittingModule cf old).V ⧸ normSubmoduleInSplitting cf T) where
  toFun g :=
    Submodule.mapQ (normSubmoduleInSplitting cf T) (normSubmoduleInSplitting cf T)
      ((tateSplittingModule cf old).ρ g) fun _ hx =>
        Submodule.mem_comap.2 (rho_mem_normSubmoduleInSplitting cf T g hx)
  map_one' := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H v => simp [Submodule.mapQ_apply]
  map_mul' g₁ g₂ := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H v => simp [Submodule.mapQ_apply, map_mul]

/-- `E(Γ'/N)` as a `ℤ[old.Gal]`-representation. -/
noncomputable abbrev reciprocityTateRep (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) : Rep ℤ old.Gal :=
  Rep.of (reciprocityTateAction cf T)

/-- The short sequence `0 → A^V / N_{V/V'}(A^{V'}) → E(Γ'/N) → I_{old} → 0` is exact. -/
theorem exact_normQuotient_reciprocityTate_aug (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    Function.Injective (normQuotientToReciprocityTate cf T) ∧
      Function.Exact (normQuotientToReciprocityTate cf T) (reciprocityTateToAug cf T) ∧
      Function.Surjective (reciprocityTateToAug cf T) := by
  have hse := tateSplittingModule_shortExact cf old
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun y => let ⟨v, hv⟩ := (Rep.epi_iff_surjective _).1 hse.epi_g y; ⟨Submodule.Quotient.mk v, hv⟩⟩
  · induction x using Submodule.Quotient.induction_on with | H a =>
    induction y using Submodule.Quotient.induction_on with | H b =>
    rw [← sub_eq_zero, ← map_sub] at hxy; obtain ⟨c, hc, hce⟩ := Submodule.mem_map.1 ((Submodule.Quotient.mk_eq_zero _).1 hxy)
    have hce' : c = a - b := (Rep.mono_iff_injective _).1 hse.mono_f hce; rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← hce']; exact hc
  · induction x using Submodule.Quotient.induction_on with | H v =>
    refine ⟨fun hx => let ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 hse.exact v).1 hx; ⟨Submodule.Quotient.mk a, by change Submodule.Quotient.mk ((tateSplittingIncl cf old).hom a) = Submodule.Quotient.mk v; rw [ha]⟩,
      fun ⟨y, hy⟩ => by induction y using Submodule.Quotient.induction_on with | H a => rw [← hy]; exact ConcreteCategory.congr_hom (tateSplittingIncl_comp_proj cf old) a⟩

/-- The `N`-coinvariants `(I_{new.Gal})_N` of the augmentation ideal of `new.Gal`, where
`N = ker(T.galHom : new.Gal →* old.Gal)`. -/
noncomputable abbrev AugIdealCoinvariants {old new : NormalLayer G}
    (T : LayerRefinement old new) : Type :=
  Representation.Coinvariants
    (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ

/-- The `new.Gal`-action preserves the `N`-coinvariant kernel of `I_{new.Gal}`. -/
theorem rho_mem_coinvariantsKer_augIdeal {old new : NormalLayer G}
    (T : LayerRefinement old new) (g : new.Gal)
    {x : (Rep.augmentationIdeal ℤ new.Gal).V}
    (hx : x ∈ Representation.Coinvariants.ker
      (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ) :
    (Rep.augmentationIdeal ℤ new.Gal).ρ g x ∈
      Representation.Coinvariants.ker
        (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ :=
  Representation.Coinvariants.le_comap_ker _ T.galHom.ker g hx

/-- The `N`-coinvariants `(V_{new})_N` of the splitting module at the refined layer `new`. -/
noncomputable abbrev SplittingCoinvariants (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) : Type :=
  Representation.Coinvariants
    (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ

/-- The `N`-norm map `(V_{new})_N → (V_{new})^N` (BS2 Prop 3.1). -/
noncomputable def splittingNormCoinvariantsToInvariants (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    SplittingCoinvariants cf T →+
      (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.invariants :=
  haveI : Fintype T.galHom.ker := Fintype.ofFinite _
  let ρN := (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ
  let normToInv : (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).V →+ ρN.invariants :=
    { toFun := fun x =>
        ⟨ρN.norm x, (Representation.mem_invariants _ _).2 fun n =>
          Representation.self_norm_apply ρN n x⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  QuotientAddGroup.lift (Representation.Coinvariants.ker ρN).toAddSubgroup normToInv <| by
    intro x hx
    change normToInv x = 0
    have hx' : x ∈ Representation.Coinvariants.ker ρN := hx
    refine Submodule.span_induction (p := fun y _ => normToInv y = 0) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨⟨n, v⟩, rfl⟩
      apply Subtype.ext
      change ρN.norm (ρN n v - v) = 0
      rw [map_sub, Representation.norm_self_apply, sub_self]
    · exact map_zero normToInv
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      apply Subtype.ext
      have ha' : ρN.norm a = 0 := congrArg Subtype.val ha
      exact (ρN.norm.map_smul r a).trans (by rw [ha', smul_zero]; rfl)

/-- **BS2 Prop 3.1 (Step 1):** Because `V_{new}` is `N`-cohomologically trivial, the norm map
`(V_{new})_N → (V_{new})^N` is bijective. -/
theorem splittingNormCoinvariantsToInvariants_bijective (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    Function.Bijective (splittingNormCoinvariantsToInvariants cf T) := by
  have : Fintype T.galHom.ker := Fintype.ofFinite _; let M := Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)
  have h0 : Subsingleton (tateCohomology M 0) := ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_tateSplittingModule cf new _ 0); have hm1 : Subsingleton (tateCohomology M (-1)) := ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_tateSplittingModule cf new _ (-1))
  have hval (v : M.V) : ((splittingNormCoinvariantsToInvariants cf T) (Representation.Coinvariants.mk M.ρ v)).1 = M.ρ.norm v := by simp only [splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]; erw [QuotientAddGroup.lift_mk']; dsimp [M]; convert rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · induction z using QuotientAddGroup.induction_on with | H v => exact (Representation.Coinvariants.mk_eq_zero M.ρ).2 <| (TauCeti.TateCohomology.HNegOneπ_eq_zero_iff (M := M) ⟨v, (hval v).symm.trans (congrArg Subtype.val hz)⟩).1 (Subsingleton.elim _ _)
  · obtain ⟨v, hv⟩ := (TauCeti.TateCohomology.H0π_eq_zero_iff (M := M) y).1 (Subsingleton.elim _ _); exact ⟨Representation.Coinvariants.mk M.ρ v, Subtype.ext ((hval v).trans hv)⟩
private theorem addHom_smul_d {M N : Type*} [AddCommGroup M] [AddCommGroup N] (m : Module ℤ M) (n : Module ℤ N) (f : M →+ N) (r : ℤ) (x : M) : f (@HSMul.hSMul ℤ M M (@instHSMul _ _ m.toDistribMulAction.toDistribSMul.toSMul) r x) = @HSMul.hSMul ℤ N N (@instHSMul _ _ n.toDistribMulAction.toDistribSMul.toSMul) r (f x) := by cases Subsingleton.elim m (AddCommGroup.toIntModule M); cases Subsingleton.elim n (AddCommGroup.toIntModule N); exact f.map_zsmul r x
private theorem addHom_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [m : Module ℤ M] [n : Module ℤ N] (f : M →+ N) (r : ℤ) (x : M) : f (r • x) = r • f x := by cases Subsingleton.elim m (AddCommGroup.toIntModule M); cases Subsingleton.elim n (AddCommGroup.toIntModule N); exact f.map_zsmul r x
private theorem intSmulEq {M : Type} [AddCommGroup M] (m : Module ℤ M) (r : ℤ) (x : M) : @HSMul.hSMul ℤ M M (@instHSMul _ _ m.toSMul) r x = r • x := by cases Subsingleton.elim m (AddCommGroup.toIntModule M); rfl
private theorem coeff_sum_single {α Γ : Type} [DecidableEq α] [DecidableEq Γ] (s : Finset α) (f : α → Γ) (c : α → ℤ) (h : Γ) : (∑ x ∈ s, MonoidAlgebra.single (f x) (c x)).coeff h = ∑ x ∈ s, if f x = h then c x else 0 := by induction s using Finset.induction_on with | empty => rw [Finset.sum_empty, Finset.sum_empty, MonoidAlgebra.coeff_zero]; rfl | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih, MonoidAlgebra.coeff_single, Finsupp.single_apply]
private theorem augIdeal_eq_sum_univCocycleOne {Γ : Type} [Group Γ] (x : (Rep.augmentationIdeal ℤ Γ).V) : x = ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g r => r • univCocycleOne Γ g := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ; rw [Finsupp.sum, map_sum]
  have h (g : Γ) (r : ℤ) : (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) = MonoidAlgebra.single g r - MonoidAlgebra.single 1 r := by have hsm := (Rep.augmentationι ℤ Γ).hom.toAddMonoidHom.map_zsmul r (univCocycleOne Γ g); change (Rep.augmentationι ℤ Γ).hom (r • univCocycleOne Γ g) = r • (Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g) at hsm; have h1 (a : Γ) : r • MonoidAlgebra.single a (1 : ℤ) = MonoidAlgebra.single a r := (by ext k; change (r • Finsupp.single a (1 : ℤ)) k = (Finsupp.single a r) k; simp); rw [hsm, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, zsmul_sub, h1 g, h1 1]
  have hc : ∑ g ∈ ((Rep.augmentationι ℤ Γ).hom x).coeff.support, MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) = 0 := by have hs (g : Γ) : MonoidAlgebra.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) = ((Rep.augmentationι ℤ Γ).hom x).coeff g • MonoidAlgebra.single (1 : Γ) 1 := (by ext k; change (Finsupp.single (1 : Γ) (((Rep.augmentationι ℤ Γ).hom x).coeff g) : Γ →₀ ℤ) k = (((Rep.augmentationι ℤ Γ).hom x).coeff g • Finsupp.single (1 : Γ) (1 : ℤ) : Γ →₀ ℤ) k; simp); simp_rw [hs, ← Finset.sum_smul]; have hsum := TauCeti.AugmentationIdeal.sum_coeff_augmentationι ℤ Γ x; rw [Finsupp.sum] at hsum; rw [hsum, zero_smul]
  simp_rw [h, Finset.sum_sub_distrib]; rw [hc, sub_zero]; exact (MonoidAlgebra.sum_coeff_single ((Rep.augmentationι ℤ Γ).hom x)).symm
private noncomputable def mkRepHom {Γ : Type} [Monoid Γ] (A B : Rep ℤ Γ) (f : A.V →+ B.V) (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) : A ⟶ B := Rep.ofHom ⟨⟨⟨f, f.map_add⟩, fun r a => addHom_smul_d A.hV2 B.hV2 f r a⟩, fun g => LinearMap.ext (hf g)⟩
private theorem coinv_ker_le_addKer {Γ M : Type} [Group Γ] [AddCommGroup M] {N : Subgroup Γ} (A : Rep ℤ Γ) (f : A.V →+ M) (hf : ∀ n : N, ∀ v, f (A.ρ n.1 v) = f v) : (Representation.Coinvariants.ker (Rep.res N.subtype A).ρ).toAddSubgroup ≤ f.ker := by intro x hx; refine Submodule.span_induction (p := fun y _ => f y = 0) ?_ (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero]) (fun r a _ ha => by rw [addHom_smul_d (Rep.res N.subtype A).hV2 (AddCommGroup.toIntModule M) f r a, ha, smul_zero]) hx; rintro _ ⟨⟨n, v⟩, rfl⟩; rw [map_sub, show (Rep.res N.subtype A).ρ n v = A.ρ n.1 v from rfl, hf, sub_self]
private theorem splittingTwist_univ {Γ : Type} [Group Γ] (A : Rep ℤ Γ) (u : groupCohomology A 2) (g h : Γ) : Rep.splittingTwist A u g (univCocycleOne Γ h) = Rep.h2Representative A u (g, h) - A.ρ g (Rep.h2Representative A u (1, 1)) := by
  rw [Rep.splittingTwist_apply, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), Finsupp.sum_single_index, Finsupp.sum_single_index]
  · have hone : Rep.h2Representative A u (g, 1) = A.ρ g (Rep.h2Representative A u (1, 1)) := (by simpa [add_comm] using (groupCohomology.mem_cocycles₂_iff (Rep.h2Representative A u)).mp (Rep.h2Representative A u).property g 1 1); rw [intSmulEq A.hV2 1, intSmulEq A.hV2 1, one_zsmul, one_zsmul, hone]
  all_goals exact (intSmulEq A.hV2 0 _).trans (zero_zsmul _)
private theorem exists_splittingIso_of_connecting {Γ : Type} [Group Γ] (A : Rep ℤ Γ) (u : groupCohomology A 2) {E : Rep ℤ Γ} (i : A ⟶ E) (p : E ⟶ Rep.augmentationIdeal ℤ Γ) (hip : i ≫ p = 0) (hE : (ShortComplex.mk i p hip).ShortExact) (hδ : groupCohomology.δ hE 1 2 rfl (groupCohomology.H1π _ (homAugmentationIdealToCocycles₁ _ (𝟙 _))) = u) : ∃ e : E ≃+ (Rep.splittingModule A u).V, (∀ g x, e (E.ρ g x) = (Rep.splittingModule A u).ρ g (e x)) ∧ (∀ a, e (i.hom a) = (Rep.splittingModuleIncl A u).hom a) ∧ (∀ x, (Rep.splittingModuleProj A u).hom (e x) = p.hom x) := by
  classical
  have hinj := (Rep.mono_iff_injective _).1 hE.mono_f; have hex := (Rep.exact_iff_function_exact _).1 hE.exact; choose y₀ hy₀ using fun g : Γ => (Rep.epi_iff_surjective _).1 hE.epi_g (univCocycleOne Γ g)
  have hd (g h : Γ) : p.hom (groupCohomology.d₁₂ E y₀ (g, h)) = 0 := by simp only [groupCohomology.d₁₂_hom_apply, map_add, map_sub, Rep.hom_comm_apply, hy₀, univCocycleOne_mul]; abel
  choose c hc using fun gh : Γ × Γ => (hex _).1 (hd gh.1 gh.2); let z₁ := homAugmentationIdealToCocycles₁ (Rep.augmentationIdeal ℤ Γ) (𝟙 _); have hδc : groupCohomology.H2π A ⟨c, groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂ hE (funext hc)⟩ = groupCohomology.H2π A (Rep.h2Representative A u) := by rw [← groupCohomology.δ₁_apply hE z₁ y₀ (funext hy₀) c (funext hc), hδ, Rep.H2π_h2Representative]
  obtain ⟨b, hb⟩ := (groupCohomology.H2π_eq_iff _ _).1 hδc; let c₁₁ := Rep.h2Representative A u (1, 1); let y : Γ → E := fun g => y₀ g - i.hom (b g + A.ρ g c₁₁); have hpi (a : A) : p.hom (i.hom a) = 0 := ConcreteCategory.congr_hom hip a; have hy_p (g : Γ) : p.hom (y g) = univCocycleOne Γ g := by simp [y, map_add, hy₀, hpi]
  have hy_cob (g h : Γ) : E.ρ g (y h) - y (g * h) + y g = i.hom (Rep.h2Representative A u (g, h) - A.ρ g c₁₁) := by have h₁ := congrArg i.hom (congrArg (· (g, h)) hb); simp only [Pi.sub_apply, groupCohomology.d₁₂_hom_apply, map_add, map_sub, Rep.hom_comm_apply] at h₁; erw [hc (g, h)] at h₁; simp only [groupCohomology.d₁₂_hom_apply] at h₁; have hmul' : E.ρ (g * h) (i.hom c₁₁) = E.ρ g (E.ρ h (i.hom c₁₁)) := (by rw [map_mul]; rfl); simp only [y, map_sub, map_add, Rep.hom_comm_apply, hmul']; rw [show i.hom (Rep.h2Representative A u (g, h)) = (E.ρ g (y₀ h) - y₀ (g * h) + y₀ g) - (E.ρ g (i.hom (b h)) - i.hom (b (g * h)) + i.hom (b g)) from by rw [h₁]; abel]; abel
  have hy_one : y 1 = 0 := (by simpa [c₁₁] using hy_cob 1 1); let s : (Rep.augmentationIdeal ℤ Γ).V →+ E := { toFun := fun x => ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g r => r • y g, map_zero' := by simp, map_add' := fun a b => by simp only [map_add, MonoidAlgebra.coeff_add]; exact Finsupp.sum_add_index (fun _ _ => zero_zsmul _) (fun _ _ _ _ => add_zsmul _ _ _) }
  have hs_univ (g : Γ) : s (univCocycleOne Γ g) = y g := by have hc' : ((Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g)).coeff = Finsupp.single g 1 - Finsupp.single 1 1 := (by ext k; rw [univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub]; rfl); change ((Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g)).coeff.sum (fun g r => r • y g) = y g; rw [hc', Finsupp.sum_sub_index (fun _ _ _ => by rw [sub_zsmul, sub_eq_add_neg]), Finsupp.sum_single_index (zero_zsmul _), Finsupp.sum_single_index (zero_zsmul _), one_zsmul, one_zsmul, hy_one, sub_zero]
  have hs_p (x : (Rep.augmentationIdeal ℤ Γ).V) : p.hom (s x) = x := by (conv_lhs => rw [augIdeal_eq_sum_univCocycleOne x]); (conv_rhs => rw [augIdeal_eq_sum_univCocycleOne x]); simp only [Finsupp.sum, map_sum, map_zsmul, hs_univ, hy_p]
  have hs_twist (g : Γ) (x : (Rep.augmentationIdeal ℤ Γ).V) : E.ρ g (s x) - s ((Rep.augmentationIdeal ℤ Γ).ρ g x) = i.hom (Rep.splittingTwist A u g x) := by (conv_lhs => rw [augIdeal_eq_sum_univCocycleOne x]); (conv_rhs => rw [augIdeal_eq_sum_univCocycleOne x]); simp only [Finsupp.sum, map_sum, map_zsmul, hs_univ, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h _ => ?_; rw [← zsmul_sub]; congr 1; rw [eq_sub_of_add_eq (univCocycleOne_mul g h).symm, map_sub s, hs_univ, hs_univ, splittingTwist_univ, ← hy_cob g h]; abel
  let Φ : (Rep.splittingModule A u).V →+ E := { toFun := fun v => s (Rep.splittingModuleEquiv A u v).1 + i.hom (Rep.splittingModuleEquiv A u v).2, map_zero' := by simp, map_add' := fun v w => by rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add]; abel }
  have hΦ_inter (g : Γ) (v : (Rep.splittingModule A u).V) : Φ ((Rep.splittingModule A u).ρ g v) = E.ρ g (Φ v) := by change s (Rep.splittingModuleEquiv A u ((Rep.splittingModule A u).ρ g v)).1 + i.hom (Rep.splittingModuleEquiv A u ((Rep.splittingModule A u).ρ g v)).2 = E.ρ g (s _ + i.hom _); simp only [Rep.splittingModuleEquiv_ρ_apply, map_add, Rep.hom_comm_apply]; have := hs_twist g (Rep.splittingModuleEquiv A u v).1; rw [sub_eq_iff_eq_add] at this; rw [this, add_assoc, add_comm (i.hom _), add_assoc]
  have hbij : Function.Bijective Φ := ⟨(injective_iff_map_eq_zero _).2 fun v hv => by have hx : (Rep.splittingModuleEquiv A u v).1 = 0 := (by have h0 := congrArg p.hom hv; rw [show p.hom (Φ v) = (Rep.splittingModuleEquiv A u v).1 from by simp [Φ, hs_p, hpi], map_zero] at h0; exact h0); have ha : (Rep.splittingModuleEquiv A u v).2 = 0 := (hinj <| by change i.hom (Rep.splittingModuleEquiv A u v).2 = i.hom 0; rw [map_zero]; simpa [Φ, hx] using hv); exact (Rep.splittingModuleEquiv A u).injective (by rw [map_zero]; exact Prod.ext hx ha), fun e => by obtain ⟨a, ha⟩ := (hex (e - s (p.hom e))).1 (by rw [map_sub, hs_p, sub_self]); exact ⟨Rep.splittingModuleMk A u (p.hom e) a, by change s _ + i.hom _ = e; rw [Rep.splittingModuleEquiv_mk, ha, add_sub_cancel]⟩⟩
  let eEquiv := (AddEquiv.ofBijective Φ hbij).symm; refine ⟨eEquiv, fun g x => (AddEquiv.ofBijective Φ hbij).injective <| (AddEquiv.ofBijective Φ hbij).apply_symm_apply (E.ρ g x) |>.trans (congrArg (E.ρ g) ((AddEquiv.ofBijective Φ hbij).apply_symm_apply x).symm |>.trans (hΦ_inter g _).symm), fun a => (AddEquiv.ofBijective Φ hbij).injective <| by change (AddEquiv.ofBijective Φ hbij) (eEquiv (i.hom a)) = Φ ((Rep.splittingModuleIncl A u).hom a); rw [(AddEquiv.ofBijective Φ hbij).apply_symm_apply]; change _ = s _ + i.hom _; rw [Rep.splittingModuleEquiv_incl_apply, map_zero, zero_add], fun x => by have h := congrArg p.hom ((AddEquiv.ofBijective Φ hbij).apply_symm_apply x); change p.hom (s (Rep.splittingModuleEquiv A u (eEquiv x)).1 + i.hom (Rep.splittingModuleEquiv A u (eEquiv x)).2) = p.hom x at h; rw [map_add, hs_p, hpi, add_zero] at h; exact (Rep.splittingModuleProj_apply A u (eEquiv x)).trans h⟩

/-- Strengthened coinflation equivalence for Tate splitting modules: extends
`exists_coinflation_splittingEquiv` with `new.Gal`-equivariance, canonical identification on
`F.level old.top` via `splittingNormCoinvariantsToInvariants`, and compatibility with
`tateSplittingProj` and `MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom`. -/
theorem exists_coinflation_splittingEquiv_strong (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    ∃ e : SplittingCoinvariants cf T ≃+ (tateSplittingModule cf old).V,
      (∀ a : F.level new.top, e (Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom a)) = (tateSplittingIncl cf old).hom ((kernelLayer T).norm F a)) ∧
      (∀ g : new.Gal, ∀ v : (tateSplittingModule cf new).V, e (Representation.Coinvariants.mk _ ((tateSplittingModule cf new).ρ g v)) =
        (tateSplittingModule cf old).ρ (T.galHom g) (e (Representation.Coinvariants.mk _ v))) ∧
      (∀ (a : F.level old.top) (w : SplittingCoinvariants cf T),
        (splittingNormCoinvariantsToInvariants cf T w).1 = (tateSplittingIncl cf new).hom ((T.repHom F).hom a) →
        e w = (tateSplittingIncl cf old).hom a) ∧
      (∀ v : (tateSplittingModule cf new).V,
        (Rep.augmentationι ℤ old.Gal).hom ((tateSplittingProj cf old).hom (e (Representation.Coinvariants.mk _ v))) =
          MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom ((Rep.augmentationι ℤ new.Gal).hom ((tateSplittingProj cf new).hom v))) := by
  classical
  let N := T.galHom.ker; have : Fintype N := Fintype.ofFinite _; let qEquiv := QuotientGroup.quotientKerEquivOfSurjective T.galHom T.galHom_surjective; have hqSymm (g : new.Gal) : qEquiv.symm (T.galHom g) = QuotientGroup.mk g := qEquiv.symm_apply_eq.2 rfl
  let invRep (M : Rep ℤ new.Gal) : Rep ℤ old.Gal := Rep.res qEquiv.symm.toMonoidHom (M.quotientToInvariants N); let E := invRep (tateSplittingModule cf new); let φN : (kernelLayer T).ground →* N := ⟨⟨fun v => ⟨QuotientGroup.mk ⟨v.1, T.same_ground ▸ old.top_le_ground v.2⟩, (T.galHom_mk_eq_one_iff _).2 v.2⟩, Subtype.ext rfl⟩, fun _ _ => Subtype.ext rfl⟩
  have hφN_ker : φN.ker = (kernelLayer T).relativeTop := by ext ⟨v, _⟩; rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one]; change QuotientGroup.mk ⟨v, _⟩ = (1 : new.Gal) ↔ _; rw [QuotientGroup.eq_one_iff]; rfl
  have hφN_surj : Function.Surjective φN := fun ⟨γ, hγ⟩ => by induction γ using QuotientGroup.induction_on with | H w => exact ⟨⟨w.1, (T.galHom_mk_eq_one_iff w).1 hγ⟩, Subtype.ext rfl⟩
  let eN : (kernelLayer T).Gal ≃* N := (@QuotientGroup.quotientMulEquivOfEq (kernelLayer T).ground _ (kernelLayer T).relativeTop φN.ker inferInstance (MonoidHom.normal_ker φN) hφN_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective φN hφN_surj); have hcardN : Fintype.card N = T.relativeDegree := by rw [← Fintype.card_congr eN.toEquiv, ← Nat.card_eq_fintype_card, ← NormalLayer.degree_eq_natCard_gal, NormalLayer.degree_eq_relIndex, kernelLayer_top, kernelLayer_ground, T.relativeDegree_def]
  let i : old.rep F ⟶ E := mkRepHom (old.rep F) E { toFun := fun a => ⟨(tateSplittingIncl cf new).hom ((T.repHom F).hom a), fun n => by change (tateSplittingModule cf new).ρ n.1 _ = _; rw [← Rep.hom_comm_apply, ← Rep.hom_comm_apply]; change (tateSplittingIncl cf new).hom ((T.repHom F).hom ((old.rep F).ρ (T.galHom n.1) a)) = _; rw [n.2, map_one, one_apply_eq_self]⟩, map_zero' := Subtype.ext (by dsimp; rw [map_zero, map_zero]), map_add' := fun a b => Subtype.ext (by change (tateSplittingIncl cf new).hom ((T.repHom F).hom (a + b)) = _; rw [map_add, map_add]; rfl) } (fun γ a => Subtype.ext <| by obtain ⟨g, rfl⟩ := T.galHom_surjective γ; dsimp [E, invRep]; rw [hqSymm]; change (tateSplittingIncl cf new).hom ((T.repHom F).hom ((old.rep F).ρ (T.galHom g) a)) = (tateSplittingModule cf new).ρ g ((tateSplittingIncl cf new).hom ((T.repHom F).hom a)); rw [← Rep.hom_comm_apply (tateSplittingIncl cf new), ← Rep.hom_comm_apply (T.repHom F)]; rfl)
  let lift : MonoidAlgebra ℤ old.Gal →+ MonoidAlgebra ℤ new.Gal := { toFun := fun v => ∑ g : new.Gal, MonoidAlgebra.single g (v.coeff (T.galHom g)), map_zero' := by simp, map_add' := fun a b => by simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib] }
  have hlift_coeff (v : MonoidAlgebra ℤ old.Gal) (g : new.Gal) : (lift v).coeff g = v.coeff (T.galHom g) := by change (∑ h : new.Gal, MonoidAlgebra.single h (v.coeff (T.galHom h))).coeff g = _; rw [coeff_sum_single]; simp
  have hlift_act (h : new.Gal) (v : MonoidAlgebra ℤ old.Gal) : (Rep.leftRegular ℤ new.Gal).ρ h (lift v) = lift ((Rep.leftRegular ℤ old.Gal).ρ (T.galHom h) v) := by ext g; rw [Representation.coeff_ofMulAction, hlift_coeff, hlift_coeff, Representation.coeff_ofMulAction, smul_eq_mul, smul_eq_mul, map_mul, map_inv]
  have hfib_card (γ : old.Gal) : (Finset.univ.filter fun g : new.Gal => T.galHom g = γ).card = Fintype.card N := by obtain ⟨g₀, rfl⟩ := T.galHom_surjective γ; refine Finset.card_bij (fun g hg => ⟨g₀⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.1 hg).2, inv_mul_cancel]⟩) (fun _ _ => Finset.mem_univ _) (fun g₁ _ g₂ _ h => mul_left_cancel (congrArg Subtype.val h)) (fun ⟨n, hn⟩ _ => ⟨g₀ * n, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_mul, MonoidHom.mem_ker.1 hn, mul_one]⟩, Subtype.ext (by group)⟩)
  have hlift_aug (v : MonoidAlgebra ℤ old.Gal) : (Rep.augmentation ℤ new.Gal).hom (lift v) = (Fintype.card N : ℤ) * (Rep.augmentation ℤ old.Gal).hom v := by rw [Rep.augmentation_hom_apply, Rep.augmentation_hom_apply, MonoidAlgebra.augmentation_eq_sum_coeff, MonoidAlgebra.augmentation_eq_sum_coeff]; have hs1 : ((lift v).coeff.sum fun _ c => c) = ∑ g : new.Gal, v.coeff (T.galHom g) := (by rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]; exact Finset.sum_congr rfl fun g _ => hlift_coeff v g); have hs2 : (v.coeff.sum fun _ c => c) = ∑ γ : old.Gal, v.coeff γ := Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl); change ((lift v).coeff.sum fun _ c => c) = (Fintype.card N : ℤ) * (v.coeff.sum fun _ c => c); rw [hs1, hs2, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (fun g _ => Finset.mem_univ (T.galHom g))]; exact Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_congr rfl (fun g hg => congrArg v.coeff (Finset.mem_filter.1 hg).2), Finset.sum_const, hfib_card γ, nsmul_eq_mul]
  have hj_ex (x : (Rep.augmentationIdeal ℤ old.Gal).V) : ∃ y, (Rep.augmentationι ℤ new.Gal).hom y = lift ((Rep.augmentationι ℤ old.Gal).hom x) := ((TauCeti.AugmentationIdeal.exact_augmentationι_augmentation ℤ new.Gal _).1 <| by change (Rep.augmentation ℤ new.Gal).hom (lift ((Rep.augmentationι ℤ old.Gal).hom x)) = 0; rw [hlift_aug, Rep.augmentationι_comp_augmentation_apply, mul_zero]); have hj_spec (x) := (hj_ex x).choose_spec
  let jI_toNew : Rep.res T.galHom (Rep.augmentationIdeal ℤ old.Gal) ⟶ Rep.augmentationIdeal ℤ new.Gal := mkRepHom _ _ { toFun := fun x => (hj_ex x).choose, map_zero' := TauCeti.AugmentationIdeal.augmentationι_injective ℤ new.Gal <| by rw [hj_spec, map_zero, map_zero, map_zero], map_add' := fun a b => TauCeti.AugmentationIdeal.augmentationι_injective ℤ new.Gal <| by rw [hj_spec, map_add, map_add, map_add, hj_spec, hj_spec] } (fun g x => TauCeti.AugmentationIdeal.augmentationι_injective ℤ new.Gal <| by change (Rep.augmentationι ℤ new.Gal).hom (hj_ex ((Rep.augmentationIdeal ℤ old.Gal).ρ (T.galHom g) x)).choose = (Rep.augmentationι ℤ new.Gal).hom ((Rep.augmentationIdeal ℤ new.Gal).ρ g (hj_ex x).choose); rw [hj_spec]; (conv_rhs => rw [Rep.hom_comm_apply, hj_spec]); rw [Rep.hom_comm_apply]; exact (hlift_act g _).symm)
  have hjI_toNew_ι (x : (Rep.augmentationIdeal ℤ old.Gal).V) : (Rep.augmentationι ℤ new.Gal).hom (jI_toNew.hom x) = lift ((Rep.augmentationι ℤ old.Gal).hom x) := hj_spec x
  let jI : Rep.augmentationIdeal ℤ old.Gal ⟶ invRep (Rep.augmentationIdeal ℤ new.Gal) := mkRepHom (Rep.augmentationIdeal ℤ old.Gal) (invRep (Rep.augmentationIdeal ℤ new.Gal)) { toFun := fun x => ⟨jI_toNew.hom x, fun n => TauCeti.AugmentationIdeal.augmentationι_injective ℤ new.Gal <| by change (Rep.augmentationι ℤ new.Gal).hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n.1 (jI_toNew.hom x)) = _; rw [Rep.hom_comm_apply, hjI_toNew_ι, hlift_act, n.2, map_one, one_apply_eq_self]⟩, map_zero' := Subtype.ext (by dsimp; simp), map_add' := fun a b => Subtype.ext (by change jI_toNew.hom (a + b) = _; rw [map_add]; rfl) } (fun γ x => Subtype.ext <| by obtain ⟨g, rfl⟩ := T.galHom_surjective γ; dsimp [invRep]; rw [hqSymm]; exact Rep.hom_comm_apply jI_toNew g x)
  let sec := Function.surjInv T.galHom_surjective; have hsec (γ : old.Gal) : T.galHom (sec γ) = γ := Function.surjInv_eq T.galHom_surjective γ
  have hinv_const (y : (invRep (Rep.augmentationIdeal ℤ new.Gal)).V) (g : new.Gal) : ((Rep.augmentationι ℤ new.Gal).hom y.1).coeff g = ((Rep.augmentationι ℤ new.Gal).hom y.1).coeff (sec (T.galHom g)) := by let n : N := ⟨g * (sec (T.galHom g))⁻¹, by simp [N, map_mul, map_inv, hsec]⟩; have hy := congrArg (Rep.augmentationι ℤ new.Gal).hom (y.2 n); change (Rep.augmentationι ℤ new.Gal).hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n.1 y.1) = _ at hy; rw [Rep.hom_comm_apply] at hy; have hc := congrArg (fun f : MonoidAlgebra ℤ new.Gal => f.coeff g) hy; rw [Representation.coeff_ofMulAction, smul_eq_mul] at hc; simpa [n, mul_assoc] using hc.symm
  have hjI_bij : Function.Bijective jI.hom := ⟨(injective_iff_map_eq_zero _).2 fun x hx => TauCeti.AugmentationIdeal.augmentationι_injective ℤ old.Gal (by ext γ; obtain ⟨g, rfl⟩ := T.galHom_surjective γ; have h0 := congrArg (fun z : (invRep (Rep.augmentationIdeal ℤ new.Gal)).V => ((Rep.augmentationι ℤ new.Gal).hom z.1).coeff g) hx; erw [hjI_toNew_ι, hlift_coeff] at h0; rw [h0]; simp), fun y => by let v : MonoidAlgebra ℤ old.Gal := ∑ γ : old.Gal, MonoidAlgebra.single γ (((Rep.augmentationι ℤ new.Gal).hom y.1).coeff (sec γ)); have hv_c (γ : old.Gal) : v.coeff γ = ((Rep.augmentationι ℤ new.Gal).hom y.1).coeff (sec γ) := (by change (∑ δ : old.Gal, MonoidAlgebra.single δ _).coeff γ = _; rw [coeff_sum_single]; simp); have hlv : lift v = (Rep.augmentationι ℤ new.Gal).hom y.1 := (by ext g; rw [hlift_coeff, hv_c, ← hinv_const y g]); obtain ⟨x, hx⟩ := (TauCeti.AugmentationIdeal.exact_augmentationι_augmentation ℤ old.Gal v).1 <| (mul_eq_zero.1 <| by rw [← hlift_aug, hlv, Rep.augmentationι_comp_augmentation_apply]).resolve_left (Nat.cast_ne_zero.2 Fintype.card_pos.ne'); exact ⟨x, Subtype.ext (TauCeti.AugmentationIdeal.augmentationι_injective ℤ new.Gal <| by erw [hjI_toNew_ι, hx, hlv])⟩⟩
  let eI := (AddEquiv.ofBijective jI.hom.toAddMonoidHom hjI_bij).symm; let jIInv : invRep (Rep.augmentationIdeal ℤ new.Gal) ⟶ Rep.augmentationIdeal ℤ old.Gal := mkRepHom _ _ eI.toAddMonoidHom fun γ y => eI.symm.injective <| by have h (z) : jI.hom (eI z) = z := eI.symm_apply_apply z; change jI.hom (eI _) = jI.hom ((Rep.augmentationIdeal ℤ old.Gal).ρ γ (eI y)); rw [h, Rep.hom_comm_apply, h]
  let pToInv : E ⟶ invRep (Rep.augmentationIdeal ℤ new.Gal) := (Rep.resFunctor qEquiv.symm.toMonoidHom).map ((Rep.quotientToInvariantsFunctor ℤ N).map (tateSplittingProj cf new)); let p : E ⟶ Rep.augmentationIdeal ℤ old.Gal := pToInv ≫ jIInv
  have hip : i ≫ p = 0 := by ext a; have h0 : (pToInv.hom (i.hom a)).1 = 0 := (by change (tateSplittingProj cf new).hom ((tateSplittingIncl cf new).hom ((T.repHom F).hom a)) = 0; rw [← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; rfl); change jIInv.hom (pToInv.hom (i.hom a)) = 0; rw [show pToInv.hom (i.hom a) = 0 from Subtype.ext h0, map_zero]
  have h1N : Subsingleton (groupCohomology (Rep.res N.subtype (new.rep F)) 1) := by have : Subsingleton ((new.subgroupLayer N).H F 1) := cf.subsingleton_h1 _; exact (((TateCohomology.isoGroupCohomology 1).app (Rep.res N.subtype (new.rep F))).symm ≪≫ (new.subgroupLayerTateIso F N 1).symm ≪≫ (new.subgroupLayer N).tateHIsoH F 1).toLinearEquiv.injective.subsingleton
  have hp_surj : Function.Surjective p.hom := fun x => by let hNsc := (ShortComplex.mk (tateSplittingIncl cf new) (tateSplittingProj cf new) (tateSplittingIncl_comp_proj cf new)).map (Rep.resFunctor N.subtype); have hNse := (tateSplittingModule_shortExact cf new).map_of_exact (Rep.resFunctor N.subtype); have hSub : Subsingleton ↑(groupCohomology.mapShortComplex₃ hNse (i := 0) (j := 1) rfl).X₃ := (by dsimp [groupCohomology.mapShortComplex₃, hNsc]; exact h1N); obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 (groupCohomology.mapShortComplex₃_exact hNse (i := 0) (j := 1) rfl) ((groupCohomology.H0Iso hNsc.X₃).inv ⟨(jI.hom x).1, (jI.hom x).2⟩) (@Subsingleton.elim _ hSub _ _); refine ⟨(groupCohomology.H0Iso hNsc.X₂).hom w, ?_⟩; have hcomm := ConcreteCategory.congr_hom (groupCohomology.map_id_comp_H0Iso_hom hNsc.g) w; change (groupCohomology.H0Iso hNsc.X₃).hom ((groupCohomology.mapShortComplex₃ hNse (i := 0) (j := 1) rfl).f w) = ((Rep.invariantsFunctor ℤ N).map hNsc.g).hom ((groupCohomology.H0Iso hNsc.X₂).hom w) at hcomm; have hv : pToInv.hom ((groupCohomology.H0Iso hNsc.X₂).hom w) = jI.hom x := (Subtype.ext <| congrArg Subtype.val <| by change ((Rep.invariantsFunctor ℤ N).map hNsc.g).hom ((groupCohomology.H0Iso hNsc.X₂).hom w) = ⟨(jI.hom x).1, (jI.hom x).2⟩; rw [← hcomm]; exact (congrArg (groupCohomology.H0Iso hNsc.X₃).hom.hom hw).trans (by simp)); change jIInv.hom (pToInv.hom _) = x; rw [hv]; exact eI.apply_symm_apply x
  have hE : (ShortComplex.mk i p hip).ShortExact := { exact := (Rep.exact_iff_function_exact _).2 fun v => ⟨fun hv => by obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 (tateSplittingModule_shortExact cf new).exact v.1).1 (congrArg Subtype.val (eI.injective (hv.trans (map_zero _).symm))); have ha_old : (a : F.toRep.V) ∈ F.level old.top := ((Formation.mem_level _).2 fun u hu => by have hn : (tateSplittingIncl cf new).hom ((new.rep F).ρ (φN ⟨u, hu⟩).1 a) = (tateSplittingIncl cf new).hom a := (by rw [Rep.hom_comm_apply, ha]; exact v.2 (φN ⟨u, hu⟩)); have hcoe := congrArg Subtype.val ((Rep.mono_iff_injective _).1 (tateSplittingModule_shortExact cf new).mono_f hn); change ((new.rep F).ρ (QuotientGroup.mk ⟨u, _⟩) a : F.toRep.V) = _ at hcoe; rwa [NormalLayer.rep_ρ_mk_apply_coe] at hcoe); exact ⟨⟨a.1, ha_old⟩, Subtype.ext <| by change (tateSplittingIncl cf new).hom ((T.repHom F).hom ⟨a.1, ha_old⟩) = v.1; rw [show (T.repHom F).hom ⟨a.1, ha_old⟩ = a from Subtype.ext (T.repHom_hom_apply_coe _ _), ha]⟩, fun ⟨a, ha⟩ => ha ▸ ConcreteCategory.congr_hom hip a⟩, mono_f := (Rep.mono_iff_injective _).2 fun a b hab => Subtype.ext <| by simpa [T.repHom_hom_apply_coe] using congrArg Subtype.val ((Rep.mono_iff_injective _).1 (tateSplittingModule_shortExact cf new).mono_f (congrArg Subtype.val hab)), epi_g := (Rep.epi_iff_surjective _).2 hp_surj }
  let zOld := homAugmentationIdealToCocycles₁ (Rep.augmentationIdeal ℤ old.Gal) (𝟙 _); let zNew := homAugmentationIdealToCocycles₁ (Rep.augmentationIdeal ℤ new.Gal) (𝟙 _)
  let E_toNew : Rep.res T.galHom E ⟶ tateSplittingModule cf new := mkRepHom (Rep.res T.galHom E) (tateSplittingModule cf new) { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl } (fun g v => by change (((tateSplittingModule cf new).quotientToInvariants N).ρ (qEquiv.symm (T.galHom g)) v).1 = _; rw [hqSymm]; rfl)
  let Φ : (ShortComplex.mk i p hip).map (Rep.resFunctor T.galHom) ⟶ ShortComplex.mk (tateSplittingIncl cf new) (tateSplittingProj cf new) (tateSplittingIncl_comp_proj cf new) := { τ₁ := T.repHom F, τ₂ := E_toNew, τ₃ := jI_toNew, comm₁₂ := by ext a; rfl, comm₂₃ := by ext v; change (tateSplittingProj cf new).hom v.1 = jI_toNew.hom (p.hom v); exact congrArg Subtype.val (eI.symm.apply_symm_apply (pToInv.hom v)).symm }
  have hnat := ConcreteCategory.congr_hom (TauCeti.groupCohomology.δ_naturality T.galHom hE (tateSplittingModule_shortExact cf new) Φ 1 2 rfl) (groupCohomology.H1π _ zOld)
  have hsum_coset (a h : new.Gal) : (∑ n : N, MonoidAlgebra.single (a * n.1) (1 : ℤ)).coeff h = if T.galHom h = T.galHom a then 1 else 0 := by
    rw [coeff_sum_single]; split_ifs with hgh
    · let n₀ : N := ⟨a⁻¹ * h, by simp [N, map_mul, map_inv, hgh]⟩; exact (Finset.sum_eq_single n₀ (fun n _ hne => ite_eq_right_iff.2 fun heq => False.elim (hne (Subtype.ext (by dsimp [n₀]; rw [← heq]; group)))) (fun hn => False.elim (hn (Finset.mem_univ _)))).trans (by simp [n₀])
    · exact Finset.sum_eq_zero fun n _ => ite_eq_right_iff.2 fun heq => False.elim (hgh (by rw [← heq, map_mul, n.2, mul_one]))
  have hmapZ : groupCohomology.map T.galHom jI_toNew 1 (groupCohomology.H1π _ zOld) = (Fintype.card N) • groupCohomology.H1π _ zNew := by
    rw [← ModuleCat.comp_apply, groupCohomology.H1π_comp_map, ModuleCat.comp_apply, show (Fintype.card N) • groupCohomology.H1π _ zNew = groupCohomology.H1π _ ((Fintype.card N : ℤ) • zNew) by rw [← map_nsmul, natCast_zsmul], groupCohomology.H1π_eq_iff]; refine ⟨∑ n : N, univCocycleOne new.Gal n.1, ?_⟩; ext g; simp only [groupCohomology.d₀₁_hom_apply, Pi.sub_apply]; apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ new.Gal; change (Rep.augmentationι ℤ new.Gal).hom (_ - _) = (Rep.augmentationι ℤ new.Gal).hom (jI_toNew.hom (zOld (T.galHom g)) - ((Fintype.card N : ℤ) • zNew) g); (conv_rhs => rw [map_sub, hjI_toNew_ι]); rw [eq_sub_iff_add_eq, ← map_add]
    have hV : (Rep.augmentationIdeal ℤ new.Gal).ρ g (∑ n : N, univCocycleOne new.Gal n.1) - ∑ n : N, univCocycleOne new.Gal n.1 + ((Fintype.card N : ℤ) • zNew) g = ∑ n : N, (univCocycleOne new.Gal (g * n.1) - univCocycleOne new.Gal n.1) := by
      calc (Rep.augmentationIdeal ℤ new.Gal).ρ g (∑ n : N, univCocycleOne new.Gal n.1) - ∑ n : N, univCocycleOne new.Gal n.1 + ((Fintype.card N : ℤ) • zNew) g
        _ = ∑ n : N, ((Rep.augmentationIdeal ℤ new.Gal).ρ g (univCocycleOne new.Gal n.1) - univCocycleOne new.Gal n.1) + (Fintype.card N : ℤ) • univCocycleOne new.Gal g := by rw [map_sum, ← Finset.sum_sub_distrib]; rfl
        _ = ∑ n : N, ((Rep.augmentationIdeal ℤ new.Gal).ρ g (univCocycleOne new.Gal n.1) - univCocycleOne new.Gal n.1 + univCocycleOne new.Gal g) := by rw [natCast_zsmul, ← Finset.card_univ (α := N), ← Finset.sum_const, ← Finset.sum_add_distrib]
        _ = ∑ n : N, (univCocycleOne new.Gal (g * n.1) - univCocycleOne new.Gal n.1) := Finset.sum_congr rfl fun n _ => by rw [univCocycleOne_mul]; abel
    rw [hV, map_sum, show ∑ n : N, (Rep.augmentationι ℤ new.Gal).hom (univCocycleOne new.Gal (g * n.1) - univCocycleOne new.Gal n.1) = ∑ n : N, (MonoidAlgebra.single (g * n.1) (1 : ℤ) - MonoidAlgebra.single n.1 1) from Finset.sum_congr rfl fun n _ => by rw [map_sub, univCocycleOne, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, TauCeti.AugmentationIdeal.ι_singleSub]; abel]; ext h; rw [Finset.sum_sub_distrib, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hsum_coset g h, show (∑ n : N, MonoidAlgebra.single n.1 (1 : ℤ)).coeff h = if T.galHom h = 1 then 1 else 0 from by simpa using hsum_coset 1 h, hlift_coeff]; change _ = ((Rep.augmentationι ℤ old.Gal).hom (univCocycleOne old.Gal (T.galHom g))).coeff (T.galHom h); rw [univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]; congr 2 <;> simp only [eq_comm]
  have hδNew : groupCohomology.δ (tateSplittingModule_shortExact cf new) 1 2 rfl (groupCohomology.H1π _ zNew) = cf.fundamentalClass new := by let c₁₁ := Rep.h2Representative (new.rep F) (cf.fundamentalClass new) (1, 1); let yNew : new.Gal → tateSplittingModule cf new := fun g => Rep.splittingModuleMk (new.rep F) (cf.fundamentalClass new) (univCocycleOne new.Gal g) ((new.rep F).ρ g c₁₁); have hc_c : (fun gh => (tateSplittingIncl cf new).hom (Rep.h2Representative (new.rep F) (cf.fundamentalClass new) gh)) = groupCohomology.d₁₂ (tateSplittingModule cf new) yNew := (funext fun ⟨g, h⟩ => (Rep.splittingModuleEquiv (new.rep F) (cf.fundamentalClass new)).injective <| by dsimp only [tateSplittingIncl, tateSplittingModule, yNew]; rw [groupCohomology.d₁₂_hom_apply, map_add, map_sub]; erw [Rep.splittingModuleEquiv_incl_apply, Rep.splittingModuleEquiv_ρ_apply, Rep.splittingModuleEquiv_mk, Rep.splittingModuleEquiv_mk, Rep.splittingModuleEquiv_mk]; refine Prod.ext (by simp only [Prod.fst_add, Prod.fst_sub, univCocycleOne_mul]; abel) ?_; rw [Prod.snd_add, Prod.snd_sub, splittingTwist_univ, map_mul]; change _ = (((new.rep F).ρ g ((new.rep F).ρ h c₁₁) + _) - (new.rep F).ρ g ((new.rep F).ρ h c₁₁)) + _; abel); erw [groupCohomology.δ₁_apply (tateSplittingModule_shortExact cf new) zNew yNew (funext fun g => by dsimp [zNew, yNew, tateSplittingProj]; rw [Rep.splittingModuleProj_apply, Rep.splittingModuleEquiv_mk]; exact (homAugmentationIdealToCocycles₁_apply (augmentationIdeal ℤ new.Gal) (𝟙 _) g).symm) _ hc_c]; exact Rep.H2π_h2Representative (new.rep F) (cf.fundamentalClass new)
  have hδOld : groupCohomology.δ hE 1 2 rfl (groupCohomology.H1π _ zOld) = cf.fundamentalClass old := by apply cf.inv_injective old; rw [← cf.inv_infl T]; have hinfl : T.cohomologyInfl F 2 (groupCohomology.δ hE 1 2 rfl (groupCohomology.H1π _ zOld)) = T.cohomologyInfl F 2 (cf.fundamentalClass old) := (by rw [T.cohomologyInfl_def]; refine hnat.trans ?_; rw [ConcreteCategory.comp_apply]; change (groupCohomology.δ (tateSplittingModule_shortExact cf new) 1 2 rfl) (groupCohomology.map T.galHom jI_toNew 1 (groupCohomology.H1π _ zOld)) = _; rw [hmapZ, map_nsmul, hδNew, hcardN, ← cf.fundamentalClass_infl T, T.cohomologyInfl_def]); rw [hinfl, cf.inv_infl T]
  obtain ⟨eInv, heInv_act, heInv_incl, heInv_proj⟩ := exists_splittingIso_of_connecting (old.rep F) (cf.fundamentalClass old) i p hip hE hδOld; let eNorm := AddEquiv.ofBijective _ (splittingNormCoinvariantsToInvariants_bijective cf T); have hval (w : (tateSplittingModule cf new).V) : (eNorm (Representation.Coinvariants.mk _ w)).1 = (Rep.res N.subtype (tateSplittingModule cf new)).ρ.norm w := by change ((splittingNormCoinvariantsToInvariants cf T) (Representation.Coinvariants.mk _ w)).1 = _; dsimp [splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]; erw [QuotientAddGroup.lift_mk']; dsimp; convert rfl
  refine ⟨eNorm.trans eInv, fun a => ?_, fun g v => ?_, fun a w hw => ?_, fun v => ?_⟩
  · have hnorm_eq : eNorm (Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom a)) = i.hom ((kernelLayer T).norm F a) := (Subtype.ext <| by rw [hval, Representation.norm, LinearMap.sum_apply]; change (∑ n : N, (tateSplittingModule cf new).ρ n.1 ((tateSplittingIncl cf new).hom a)) = _; rw [Finset.sum_congr rfl fun n _ => (Rep.hom_comm_apply (tateSplittingIncl cf new) n.1 a).symm, ← map_sum]; change (tateSplittingIncl cf new).hom _ = (tateSplittingIncl cf new).hom _; congr 1; ext; erw [T.repHom_hom_apply_coe, NormalLayer.norm_apply_coe]; change (F.level new.top).subtype _ = _; rw [map_sum]; refine (Fintype.sum_equiv eN.toEquiv _ _ fun γ => ?_).symm; induction γ using QuotientGroup.induction_on with | H w => exact (NormalLayer.rep_ρ_mk_apply_coe new F ⟨w.1, T.same_ground ▸ old.top_le_ground w.2⟩ a).trans (NormalLayer.rep_ρ_mk_apply_coe (kernelLayer T) F w ⟨a.1, a.2⟩).symm); change eInv (eNorm _) = _; rw [hnorm_eq]; exact heInv_incl _
  · have hact_eq : eNorm (Representation.Coinvariants.mk _ ((tateSplittingModule cf new).ρ g v)) = E.ρ (T.galHom g) (eNorm (Representation.Coinvariants.mk _ v)) := (Subtype.ext <| by rw [hval]; change _ = (((tateSplittingModule cf new).quotientToInvariants N).ρ (qEquiv.symm (T.galHom g)) _).1; rw [hqSymm]; change _ = (tateSplittingModule cf new).ρ g (eNorm (Representation.Coinvariants.mk _ v)).1; rw [Representation.norm, LinearMap.sum_apply, hval, Representation.norm, LinearMap.sum_apply, map_sum]; let eConj : N ≃ N := ⟨fun n => ⟨g⁻¹ * n.1 * g, by simp [N, map_mul, map_inv, MonoidHom.mem_ker.1 n.2]⟩, fun n => ⟨g * n.1 * g⁻¹, by simp [N, map_mul, map_inv, MonoidHom.mem_ker.1 n.2]⟩, fun _ => Subtype.ext (by group), fun _ => Subtype.ext (by group)⟩; refine Fintype.sum_equiv eConj _ _ fun n => ?_; change (tateSplittingModule cf new).ρ n.1 ((tateSplittingModule cf new).ρ g v) = (tateSplittingModule cf new).ρ g ((tateSplittingModule cf new).ρ (eConj n).1 v); simp only [← mul_apply_eq_comp, ← map_mul]; congr 2; dsimp [eConj]; group); change eInv (eNorm _) = _; rw [hact_eq, heInv_act]; rfl
  · have hew : eNorm w = i.hom a := Subtype.ext hw; change eInv (eNorm w) = _; rw [hew]; exact heInv_incl a
  · have hnorm_map (w : MonoidAlgebra ℤ new.Gal) : lift (MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom w) = ∑ n : N, (Rep.leftRegular ℤ new.Gal).ρ n.1 w := by
      induction w using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
      | single h c =>
        ext g; have hs : MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom (MonoidAlgebra.single h c) = MonoidAlgebra.single (T.galHom h) c := by ext k; simp [MonoidAlgebra.mapDomainLinearMap]
        rw [hs, hlift_coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]; have hlr (n : N) : (Rep.leftRegular ℤ new.Gal).ρ n.1 (MonoidAlgebra.single h c) = MonoidAlgebra.single (n.1 * h) c := by simp [Representation.leftRegular_apply_eq_single_mul]
        simp_rw [hlr]; rw [coeff_sum_single]; split_ifs with hgh
        · let n₀ : N := ⟨g * h⁻¹, by simp [N, map_mul, map_inv, hgh]⟩; symm
          exact (Finset.sum_eq_single n₀ (fun n _ hne => ite_eq_right_iff.2 fun heq => False.elim (hne (Subtype.ext (by dsimp [n₀]; rw [← heq]; group)))) (fun hn => False.elim (hn (Finset.mem_univ _)))).trans (by simp [n₀])
        · exact (Finset.sum_eq_zero fun n _ => ite_eq_right_iff.2 fun heq => False.elim (hgh (by rw [← heq, map_mul, n.2, one_mul]))).symm
    ext γ; obtain ⟨g, rfl⟩ := T.galHom_surjective γ
    rw [← hlift_coeff, ← hjI_toNew_ι]; change ((Rep.augmentationι ℤ new.Gal).hom (jI.hom ((tateSplittingProj cf old).hom (eInv (eNorm (Representation.Coinvariants.mk _ v))))).1).coeff g = _
    rw [tateSplittingProj, heInv_proj]; have hji : jI.hom (p.hom (eNorm (Representation.Coinvariants.mk _ v))) = pToInv.hom (eNorm (Representation.Coinvariants.mk _ v)) := eI.symm_apply_apply _
    rw [hji]; change ((Rep.augmentationι ℤ new.Gal).hom ((tateSplittingProj cf new).hom (eNorm (Representation.Coinvariants.mk _ v)).1)).coeff g = _
    rw [hval, Representation.norm, LinearMap.sum_apply, map_sum, map_sum, ← hlift_coeff, hnorm_map]
    exact congrArg (fun f : MonoidAlgebra ℤ new.Gal => f.coeff g) (Finset.sum_congr rfl fun n _ => by change (Rep.augmentationι ℤ new.Gal).hom ((tateSplittingProj cf new).hom ((tateSplittingModule cf new).ρ n.1 v)) = _; rw [Rep.hom_comm_apply, Rep.hom_comm_apply])

/-- **BS2 Prop 3.1 / DKSW Lemma 5.2 (Coinflation for Tate sequences):** `(V_{new})_N` is
canonically isomorphic to `V_{old}` as an extension of `I_{old}` by `A^V`, compatibly with
the norm `N_{V/V'} : A^{V'} → A^V`. -/
theorem exists_coinflation_splittingEquiv (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    ∃ e : SplittingCoinvariants cf T ≃+ (tateSplittingModule cf old).V,
      ∀ a : F.level new.top,
        e (Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom a)) =
          (tateSplittingIncl cf old).hom ((kernelLayer T).norm F a) :=
  let ⟨e, h₁, _, _, _⟩ := exists_coinflation_splittingEquiv_strong cf T
  ⟨e, h₁⟩

/-- **DKSW Lemma 5.3:** On `N`-coinvariants of the splitting sequence `0 → A^{V'} → V_{new} → I_{Γ'} → 0`,
the connecting map identifies `A^V / N_{V/V'}(A^{V'})` with `(kernelLayer T).Galᵃᵇ` via
`cf.artinEquiv (kernelLayer T)`. -/
theorem exists_finiteReciprocityIsoAugCoinv (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    ∃ e : ReciprocityTateModule cf T ≃+ AugIdealCoinvariants T,
      ∀ g : new.Gal, ∀ x : ReciprocityTateModule cf T,
        e ((reciprocityTateRep cf T).ρ (T.galHom g) x) =
          Submodule.mapQ _ _ ((Rep.augmentationIdeal ℤ new.Gal).ρ g)
            (fun _ hx => Submodule.mem_comap.2 (rho_mem_coinvariantsKer_augIdeal T g hx))
            (e x) := by
  obtain ⟨e, he₁, he₂, _, _⟩ := exists_coinflation_splittingEquiv_strong cf T; let ρNV := (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ; let ρNI := (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
  let πN : SplittingCoinvariants cf T →+ AugIdealCoinvariants T := QuotientAddGroup.lift (Representation.Coinvariants.ker ρNV).toAddSubgroup ((Representation.Coinvariants.mk ρNI).toAddMonoidHom.comp (tateSplittingProj cf new).hom.toAddMonoidHom) (coinv_ker_le_addKer (tateSplittingModule cf new) _ fun n v => by change Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom ((tateSplittingModule cf new).ρ n.1 v)) = Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom v); rw [Rep.hom_comm_apply, ← sub_eq_zero, ← map_sub]; exact (Representation.Coinvariants.mk_eq_zero ρNI).2 (Submodule.subset_span ⟨⟨n, _⟩, rfl⟩))
  let f : (tateSplittingModule cf old).V →+ AugIdealCoinvariants T := πN.comp e.symm.toAddMonoidHom; have hf_ker : (normSubmoduleInSplitting cf T).toAddSubgroup ≤ f.ker := by rintro _ ⟨y, hy, rfl⟩; obtain ⟨a, ha⟩ := (NormalLayer.mem_normSubgroup (kernelLayer T) F).1 hy; let a' : F.level new.top := ⟨a.1, a.2⟩; change πN (e.symm ((tateSplittingIncl cf old).hom y)) = 0; rw [← ha, show (kernelLayer T).norm F a = (kernelLayer T).norm F a' from rfl, ← he₁ a', e.symm_apply_apply]; change Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom ((tateSplittingIncl cf new).hom a')) = 0; rw [← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; simp
  let q : ReciprocityTateModule cf T →+ AugIdealCoinvariants T := QuotientAddGroup.lift (normSubmoduleInSplitting cf T).toAddSubgroup f hf_ker; have hsurjP := (Rep.epi_iff_surjective _).1 (tateSplittingModule_shortExact cf new).epi_g
  have hker_surj : ∀ y ∈ Representation.Coinvariants.ker ρNI, ∃ x ∈ Representation.Coinvariants.ker ρNV, (tateSplittingProj cf new).hom x = y := fun y hy => Submodule.span_induction (by rintro _ ⟨⟨n, z⟩, rfl⟩; obtain ⟨v, hv⟩ := hsurjP z; exact ⟨ρNV n v - v, Submodule.subset_span ⟨⟨n, v⟩, rfl⟩, by rw [map_sub, show (tateSplittingProj cf new).hom (ρNV n v) = ρNI n ((tateSplittingProj cf new).hom v) from Rep.hom_comm_apply _ n.1 v, hv]⟩) ⟨0, Submodule.zero_mem _, map_zero _⟩ (fun _ _ _ _ ⟨xa, hxa, ha⟩ ⟨xb, hxb, hb⟩ => ⟨xa + xb, Submodule.add_mem _ hxa hxb, by rw [map_add, ha, hb]⟩) (fun r _ _ ⟨xa, hxa, ha⟩ => ⟨@HSMul.hSMul ℤ _ _ (@instHSMul _ _ (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).hV2.toSMul) r xa, Submodule.smul_mem _ r hxa, by rw [intSmulEq (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).hV2, intSmulEq (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).hV2, map_zsmul, ha]⟩) hy
  have hq_bij : Function.Bijective q := ⟨(injective_iff_map_eq_zero _).2 fun z hz => by induction z using QuotientAddGroup.induction_on with | H v => obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective _ (e.symm v); obtain ⟨k, hk, hpk⟩ := hker_surj _ ((Representation.Coinvariants.mk_eq_zero ρNI).1 (by change πN (Representation.Coinvariants.mk ρNV w) = 0; rw [show Representation.Coinvariants.mk ρNV w = e.symm v from hw]; exact hz)); obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 (tateSplittingModule_shortExact cf new).exact (w - k)).1 (by change (tateSplittingProj cf new).hom (w - k) = 0; rw [map_sub]; exact sub_eq_zero.2 hpk.symm); rw [show v = (tateSplittingIncl cf old).hom ((kernelLayer T).norm F a) by rw [← he₁ a, ha, show Representation.Coinvariants.mk ρNV (w - k) = e.symm v by rw [map_sub, (Representation.Coinvariants.mk_eq_zero ρNV).2 hk, sub_zero]; exact hw, e.apply_symm_apply]]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem ((NormalLayer.mem_normSubgroup (kernelLayer T) F).2 ⟨a, rfl⟩)), fun y => by obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ y; obtain ⟨w, hw⟩ := hsurjP x; exact ⟨Submodule.Quotient.mk (e (Representation.Coinvariants.mk ρNV w)), by change πN (e.symm (e (Representation.Coinvariants.mk ρNV w))) = y; rw [e.symm_apply_apply]; change Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom w) = y; rw [hw]; exact hx⟩⟩
  refine ⟨AddEquiv.ofBijective q hq_bij, fun g x => ?_⟩; induction x using QuotientAddGroup.induction_on with | H v => obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective _ (e.symm v); have heact : e.symm ((tateSplittingModule cf old).ρ (T.galHom g) v) = Representation.Coinvariants.mk ρNV ((tateSplittingModule cf new).ρ g w) := e.injective (by rw [e.apply_symm_apply, he₂, show e (Representation.Coinvariants.mk ρNV w) = v by rw [show Representation.Coinvariants.mk ρNV w = e.symm v from hw, e.apply_symm_apply]]); change πN (e.symm ((tateSplittingModule cf old).ρ (T.galHom g) v)) = Submodule.mapQ _ _ ((Rep.augmentationIdeal ℤ new.Gal).ρ g) _ (πN (e.symm v)); rw [heact, ← hw]; change Representation.Coinvariants.mk ρNI ((tateSplittingProj cf new).hom ((tateSplittingModule cf new).ρ g w)) = _; rw [Rep.hom_comm_apply]; rfl

/-- **BS2 Lemma 3.3(1) / DKSW Thm 5.1(2) (Finite-level class-formation duality):**
For any `old.Gal`-module `A` (viewed as a `new.Gal`-module via `T.galHom`),
`Hom_{ℤ[old.Gal]}(E(Γ'/N), A)` is additively equivalent to `Z¹(Γ', A)`. -/
theorem exists_homReciprocityTateEquivCocycles₁ (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) (A : Rep ℤ old.Gal) :
    Nonempty ((reciprocityTateRep cf T ⟶ A) ≃+
      groupCohomology.cocycles₁ (Rep.res T.galHom A)) := by
  obtain ⟨e, he⟩ := exists_finiteReciprocityIsoAugCoinv cf T; let ρNI := (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
  let toI : (reciprocityTateRep cf T ⟶ A) →+ (Rep.augmentationIdeal ℤ new.Gal ⟶ Rep.res T.galHom A) := { toFun := fun f => mkRepHom _ _ (f.hom.toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp (Representation.Coinvariants.mk ρNI).toAddMonoidHom)) fun g x => by have hes : e.symm (Representation.Coinvariants.mk ρNI ((Rep.augmentationIdeal ℤ new.Gal).ρ g x)) = (reciprocityTateRep cf T).ρ (T.galHom g) (e.symm (Representation.Coinvariants.mk ρNI x)) := e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply]; rfl); change f.hom (e.symm (Representation.Coinvariants.mk ρNI ((Rep.augmentationIdeal ℤ new.Gal).ρ g x))) = A.ρ (T.galHom g) (f.hom (e.symm (Representation.Coinvariants.mk ρNI x))); rw [hes, Rep.hom_comm_apply], map_zero' := by ext x; rfl, map_add' := fun _ _ => by ext x; rfl }
  refine ⟨AddEquiv.ofBijective ((homAugmentationIdealToCocycles₁ (Rep.res T.galHom A)).toAddMonoidHom.comp toI) ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun c => ?_⟩⟩
  · have hI : toI f = 0 := (homAugmentationIdealToCocycles₁_bijective (Rep.res T.galHom A)).1 (hf.trans (map_zero _).symm); ext v; obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ (e v); have h0 := ConcreteCategory.congr_hom hI x; change f.hom (e.symm (Representation.Coinvariants.mk ρNI x)) = 0 at h0; rwa [show e.symm (Representation.Coinvariants.mk ρNI x) = v by rw [show Representation.Coinvariants.mk ρNI x = e v from hx, e.symm_apply_apply]] at h0
  · obtain ⟨h, hh⟩ := (homAugmentationIdealToCocycles₁_bijective (Rep.res T.galHom A)).2 c; have hker := coinv_ker_le_addKer (N := T.galHom.ker) (Rep.augmentationIdeal ℤ new.Gal) h.hom.toAddMonoidHom fun n z => by change h.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n.1 z) = h.hom z; rw [Rep.hom_comm_apply]; change A.ρ (T.galHom n.1) (h.hom z) = h.hom z; rw [n.2, map_one, one_apply_eq_self]
    let f : reciprocityTateRep cf T ⟶ A := mkRepHom (reciprocityTateRep cf T) A ((QuotientAddGroup.lift (Representation.Coinvariants.ker ρNI).toAddSubgroup h.hom.toAddMonoidHom hker).comp e.toAddMonoidHom) fun γ v => by obtain ⟨g, rfl⟩ := T.galHom_surjective γ; obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ (e v); have hgx : e ((reciprocityTateRep cf T).ρ (T.galHom g) v) = Representation.Coinvariants.mk ρNI ((Rep.augmentationIdeal ℤ new.Gal).ρ g x) := (by rw [he, ← hx]; rfl); change QuotientAddGroup.lift _ h.hom.toAddMonoidHom hker (e _) = A.ρ (T.galHom g) (QuotientAddGroup.lift _ h.hom.toAddMonoidHom hker (e v)); rw [hgx, ← hx]; change h.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ g x) = A.ρ (T.galHom g) (h.hom x); exact Rep.hom_comm_apply h g x
    refine ⟨f, ?_⟩; have htf : toI f = h := (by ext x; change QuotientAddGroup.lift _ h.hom.toAddMonoidHom hker (e (e.symm (Representation.Coinvariants.mk ρNI x))) = h.hom x; rw [e.apply_symm_apply]; rfl); change homAugmentationIdealToCocycles₁ (Rep.res T.galHom A) (toI f) = c; rw [htf, hh]

/-- **DKSW Thm 5.1(3) / BS2 Lemma 3.3(1):** The universal `1`-cocycle
`Γ' → E(Γ'/N)` has image spanning `E(Γ'/N)` over `ℤ`. -/
theorem exists_finiteUnivCocycle_span_eq_top (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new) :
    ∃ κ : groupCohomology.cocycles₁ (Rep.res T.galHom (reciprocityTateRep cf T)),
      Submodule.span ℤ (Set.range κ.1) = ⊤ := by
  obtain ⟨e, he⟩ := exists_finiteReciprocityIsoAugCoinv cf T; let ρNI := (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ; let κFun : new.Gal → ReciprocityTateModule cf T := fun g => e.symm (Representation.Coinvariants.mk ρNI (univCocycleOne new.Gal g))
  have hκ : κFun ∈ groupCohomology.cocycles₁ (Rep.res T.galHom (reciprocityTateRep cf T)) := (groupCohomology.mem_cocycles₁_iff (A := Rep.res T.galHom (reciprocityTateRep cf T)) κFun).2 fun g h => e.injective <| by change e (κFun (g * h)) = e ((reciprocityTateRep cf T).ρ (T.galHom g) (κFun h) + κFun g); rw [map_add, he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]; change Representation.Coinvariants.mk ρNI (univCocycleOne new.Gal (g * h)) = Representation.Coinvariants.mk ρNI ((Rep.augmentationIdeal ℤ new.Gal).ρ g (univCocycleOne new.Gal h) + univCocycleOne new.Gal g); rw [univCocycleOne_mul]
  refine ⟨⟨κFun, hκ⟩, eq_top_iff.2 fun v _ => ?_⟩; obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ (e v); have hv : v = ((Rep.augmentationι ℤ new.Gal).hom x).coeff.sum fun g r => r • κFun g := (by apply e.injective; rw [← show Representation.Coinvariants.mk ρNI x = e v from hx]; (conv_lhs => rw [augIdeal_eq_sum_univCocycleOne x]); rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun g _ => ?_; change Representation.Coinvariants.mk ρNI (_ • univCocycleOne new.Gal g) = e (_ • κFun g); erw [addHom_smul (Representation.Coinvariants.mk ρNI).toAddMonoidHom, addHom_smul e.toAddMonoidHom]; dsimp [κFun]; rw [e.apply_symm_apply]); rw [hv, Finsupp.sum]; exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

end Lib.ClassField.ClassFormationDuality
