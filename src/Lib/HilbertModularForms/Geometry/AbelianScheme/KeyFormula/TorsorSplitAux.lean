module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Connectedness of Abelian Schemes and Field-Point Evaluation Helpers

Provides:
1. `connectedSpace_abelianScheme`: an abelian scheme over a connected base is connected.
2. `nontrivial_globalSections_of_nonempty`: global sections of a nonempty scheme are nontrivial.
3. `evalOnOpen`, `evalOnOpen_comp`, `evalOnOpen_eq_fromSpec`, and
   `finrank_baseChange_sections_eq_rank`: field-point evaluation and base-change finrank of
   sections of a `FiniteLocallyFreeSheaf`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- An abelian scheme over a connected base is connected. -/
theorem connectedSpace_abelianScheme {S : Scheme.{0}} [ConnectedSpace S] (A : AbelianScheme S) :
    ConnectedSpace A.toScheme := by
  have hne : Nonempty A.toScheme := ⟨A.zeroSection (Classical.arbitrary S)⟩
  refine { toNonempty := hne, toPreconnectedSpace := ⟨isPreconnected_iff_subset_of_disjoint_closed.mpr fun U V hUc hVc huv hdisj0 ↦ ?_⟩ }
  have hdisj : Disjoint U V :=
    Set.disjoint_iff_inter_eq_empty.mpr (by simpa [Set.univ_inter] using hdisj0)
  have hUo : IsOpen U := by
    have : U = Vᶜ := Set.Subset.antisymm (fun x hxU hxV ↦ Set.disjoint_left.mp hdisj hxU hxV)
      fun x hx ↦ (huv trivial).resolve_right hx
    rw [this]; exact hVc.isOpen_compl
  have hVo : IsOpen V := by
    have : V = Uᶜ := Set.Subset.antisymm (fun x hxV hxU ↦ Set.disjoint_left.mp hdisj hxU hxV)
      fun x hx ↦ (huv trivial).resolve_left hx
    rw [this]; exact hUc.isOpen_compl
  let π := A.toOver.hom
  have hopen : IsOpenMap π.base := π.isOpenMap
  have hfib_conn (s : S) : _root_.IsPreconnected (π.base ⁻¹' {s}) := by
    let fs : Spec (.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
    let Z := pullback π fs
    have hpb := IsPullback.of_hasPullback π fs
    have hZconn : ConnectedSpace Z :=
      GeometricallyConnected.geometrically_connectedSpace fs (pullback.fst π fs) (pullback.snd π fs) hpb
    have hrange : Set.range (pullback.fst π fs).base = π.base ⁻¹' {s} := by
      ext a; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, rfl⟩
        have hw := congrArg (fun φ : Z ⟶ S ↦ φ.base z) pullback.condition
        change π.base ((pullback.fst π fs).base z) = fs.base ((pullback.snd π fs).base z) at hw
        rw [hw, S.fromSpecResidueField_apply]
      · intro ha
        obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hpb a default
          (ha.trans (S.fromSpecResidueField_apply s default).symm)
        exact ⟨y, hy⟩
    rw [← hrange, ← Set.image_univ]
    exact isPreconnected_univ.image _ (pullback.fst π fs).continuous.continuousOn
  have hsep (s : S) : π.base ⁻¹' {s} ⊆ U ∨ π.base ⁻¹' {s} ⊆ V :=
    isPreconnected_iff_subset_of_disjoint_closed.mp (hfib_conn s) U V hUc hVc
      (fun a _ ↦ huv trivial) (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.inter_empty])
  have hdisj_img : Disjoint (π.base '' U) (π.base '' V) := by
    rw [Set.disjoint_left]
    rintro s ⟨a, haU, rfl⟩ ⟨b, hbV, hba⟩
    rcases hsep (π.base a) with hsubU | hsubV
    · exact Set.disjoint_left.mp hdisj (hsubU hba) hbV
    · exact Set.disjoint_left.mp hdisj haU (hsubV rfl)
  have hsurj : Function.Surjective π.base := fun s ↦ ⟨A.zeroSection.base s,
    congrArg (fun φ : S ⟶ S ↦ φ.base s) A.zeroSection_comp_toOver_hom⟩
  have hcov_img : (Set.univ : Set S) ⊆ (π.base '' U) ∪ (π.base '' V) := fun s _ ↦ by
    obtain ⟨a, rfl⟩ := hsurj s
    rcases huv (Set.mem_univ a) with haU | haV
    · exact Or.inl ⟨a, haU, rfl⟩
    · exact Or.inr ⟨a, haV, rfl⟩
  have hsub : (Set.univ : Set S) ⊆ π.base '' U ∨ (Set.univ : Set S) ⊆ π.base '' V := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    obtain ⟨s₁, -, hs₁⟩ := Set.not_subset.mp h1
    obtain ⟨s₂, -, hs₂⟩ := Set.not_subset.mp h2
    have hs₁V : s₁ ∈ π.base '' V := (hcov_img trivial).resolve_left hs₁
    have hs₂U : s₂ ∈ π.base '' U := (hcov_img trivial).resolve_right hs₂
    obtain ⟨s, -, hsU, hsV⟩ := (isPreconnected_univ (α := S))
      (π.base '' U) (π.base '' V) (hopen U hUo) (hopen V hVo) hcov_img
      ⟨s₂, trivial, hs₂U⟩ ⟨s₁, trivial, hs₁V⟩
    exact Set.disjoint_left.mp hdisj_img hsU hsV
  rcases hsub with hU' | hV'
  · left; intro a _
    rcases hsep (π.base a) with h | h
    · exact h rfl
    · obtain ⟨b, hbU, hba⟩ := hU' trivial
      exact absurd (h hba) (Set.disjoint_left.mp hdisj hbU)
  · right; intro a _
    rcases hsep (π.base a) with h | h
    · obtain ⟨b, hbV, hba⟩ := hV' trivial
      exact absurd (h hba) (Set.disjoint_right.mp hdisj hbV)
    · exact h rfl

/-- Global sections of any nonempty scheme are nontrivial. -/
lemma nontrivial_globalSections_of_nonempty (S : Scheme.{0}) [Nonempty S] :
    Nontrivial Γ(S, ⊤) := by
  let s₀ : S := Classical.arbitrary S
  have : Nontrivial (S.presheaf.stalk s₀) := inferInstance
  exact (S.presheaf.germ ⊤ s₀ trivial).hom.domain_nontrivial

/-- Evaluation ring homomorphism `Γ(X, U) →+* Ω` for a field point `p : Spec Ω ⟶ X` landing in `U`. -/
def evalOnOpen {X : Scheme.{0}} {Ω : Type} [Field Ω]
    (U : X.Opens) (p : Spec (.of Ω) ⟶ X) (hp : p.base default ∈ U) :
    Γ(X, U) →+* Ω :=
  have htop : p ⁻¹ᵁ U = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ by rw [Subsingleton.elim z default]; exact hp
  (p.app U ≫ (Spec (.of Ω)).presheaf.map (eqToHom htop.symm).op ≫
    (Scheme.ΓSpecIso (.of Ω)).hom).hom

lemma evalOnOpen_comp {X Y : Scheme.{0}} {Ω : Type} [Field Ω]
    (g : X ⟶ Y) (U : Y.Opens) (p : Spec (.of Ω) ⟶ X) (hp : (p ≫ g).base default ∈ U) :
    (evalOnOpen (g ⁻¹ᵁ U) p hp).comp (g.app U).hom = evalOnOpen U (p ≫ g) hp := by
  ext r
  dsimp only [evalOnOpen, RingHom.comp_apply]
  have h1 := ConcreteCategory.congr_hom (Scheme.Hom.comp_app p g U) r
  have htop1 : p ⁻¹ᵁ (g ⁻¹ᵁ U) = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ by rw [Subsingleton.elim z default]; exact hp
  have htop2 : (p ≫ g) ⁻¹ᵁ U = ⊤ := htop1
  change (Scheme.ΓSpecIso (.of Ω)).hom.hom
      (((Spec (.of Ω)).presheaf.map (eqToHom htop1.symm).op) ((p.app (g ⁻¹ᵁ U)) ((g.app U) r))) =
    (Scheme.ΓSpecIso (.of Ω)).hom.hom
      (((Spec (.of Ω)).presheaf.map (eqToHom htop2.symm).op) (((p ≫ g).app U) r))
  exact congrArg (fun z ↦ (Scheme.ΓSpecIso (.of Ω)).hom.hom
    (((Spec (.of Ω)).presheaf.map (eqToHom htop2.symm).op) z)) h1.symm

lemma evalOnOpen_eq_fromSpec {X : Scheme.{0}} {Ω : Type} [Field Ω]
    {U : X.Opens} (hU : IsAffineOpen U) (p : Spec (.of Ω) ⟶ X) (hp : p.base default ∈ U) :
    p = Spec.map (CommRingCat.ofHom (evalOnOpen U p hp)) ≫ hU.fromSpec := by
  have hsub : Set.range p.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z default, Scheme.Opens.range_ι]; exact hp
  let pU : Spec (.of Ω) ⟶ U.toScheme := IsOpenImmersion.lift U.ι p hsub
  let q : Spec (.of Ω) ⟶ Spec Γ(X, U) := pU ≫ hU.isoSpec.hom
  have hqp : q ≫ hU.fromSpec = p := by
    rw [Category.assoc, hU.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]
  let φ : Γ(X, U) ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage q).unop
  have hqspec : Spec.map φ = q := Scheme.Spec.map_preimage q
  have htop : p ⁻¹ᵁ U = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ by rw [Subsingleton.elim z default]; exact hp
  have hφ_eq : φ = CommRingCat.ofHom (evalOnOpen U p hp) := by
    have hnat := q.naturality (eqToHom hU.fromSpec_preimage_self).op
    have hspec_top : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = φ := by
      rw [← hqspec]
      have hgn := Scheme.ΓSpecIso_inv_naturality φ
      rw [← Category.assoc, ← hgn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hca := Scheme.Hom.congr_app hqp.symm U
    have hpreEq : p ⁻¹ᵁ U = q ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) := by rw [← hqp, Scheme.Hom.comp_preimage]
    have hmor : p.app U ≫ (Spec (.of Ω)).presheaf.map (eqToHom htop.symm).op =
        (Scheme.ΓSpecIso Γ(X, U)).inv ≫ q.appTop := by
      have hca' := congrArg (· ≫ (Spec (.of Ω)).presheaf.map (eqToHom htop.symm).op) hca
      change p.app U ≫ (Spec (.of Ω)).presheaf.map (eqToHom htop.symm).op =
        ((hU.fromSpec.app U ≫ q.app (hU.fromSpec ⁻¹ᵁ U)) ≫
          (Spec (.of Ω)).presheaf.map (eqToHom hpreEq).op) ≫
          (Spec (.of Ω)).presheaf.map (eqToHom htop.symm).op at hca'
      refine hca'.trans ?_
      rw [hU.fromSpec_app_self, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc ((Spec Γ(X, U)).presheaf.map _), hnat, Category.assoc,
        ← (Spec (.of Ω)).presheaf.map_comp, ← (Spec (.of Ω)).presheaf.map_comp]
      have hid : (((TopologicalSpace.Opens.map q.base).map (eqToHom hU.fromSpec_preimage_self)).op ≫
          (eqToHom hpreEq).op ≫ (eqToHom htop.symm).op : op (q ⁻¹ᵁ ⊤) ⟶ op ⊤) = 𝟙 _ :=
        Subsingleton.elim _ _
      exact congrArg ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ ·)
        ((congrArg (q.appTop ≫ ·) ((congrArg (Spec (.of Ω)).presheaf.map hid).trans
          ((Spec (.of Ω)).presheaf.map_id _))).trans (Category.comp_id _))
    dsimp only [evalOnOpen]
    rw [← hspec_top, ← Category.assoc, ← hmor, Category.assoc]; rfl
  rw [← hφ_eq, hqspec, hqp]

lemma finrank_baseChange_sections_eq_rank {X : Scheme.{0}} {Ω : Type} [Field Ω]
    (L : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U)
    (p : Spec (.of Ω) ⟶ X) (hp : p.base default ∈ U) :
    letI : Algebra Γ(X, U) Ω := (evalOnOpen U p hp).toAlgebra
    Module.finrank Ω (Ω ⊗[Γ(X, U)] Γ(L.obj, U)) = L.rank (p.base default) := by
  let _ : Algebra Γ(X, U) Ω := (evalOnOpen U p hp).toAlgebra
  obtain ⟨_, hproj⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen L.obj).mp
    L.property U hU
  have : Module.Flat Γ(X, U) Γ(L.obj, U) := Module.Flat.of_projective
  let q : PrimeSpectrum Γ(X, U) := ⟨RingHom.ker (evalOnOpen U p hp), RingHom.ker_isPrime _⟩
  have hq_pt : hU.fromSpec.base q = p.base default := by
    have hpt := congrArg (fun φ : Spec (.of Ω) ⟶ X ↦ φ.base default) (evalOnOpen_eq_fromSpec hU p hp)
    refine Eq.trans ?_ hpt.symm
    change hU.fromSpec.base q =
      hU.fromSpec.base ((Spec.map (CommRingCat.ofHom (evalOnOpen U p hp))).base default)
    congr 1
  have hb := TensorProduct.isBaseChange Γ(X, U) Γ(L.obj, U) Ω
  have h1 := Module.rankAtStalk_isBaseChange hb (default : PrimeSpectrum Ω)
  have hcom : (default : PrimeSpectrum Ω).comap (algebraMap Γ(X, U) Ω) = q := by
    apply PrimeSpectrum.ext
    have hdef : (default : PrimeSpectrum Ω).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (default : PrimeSpectrum Ω).isPrime.ne_top
    change Ideal.comap (evalOnOpen U p hp) (default : PrimeSpectrum Ω).asIdeal =
      RingHom.ker (evalOnOpen U p hp)
    rw [hdef]
    rfl
  rw [Module.rankAtStalk_eq_finrank_of_free, hcom,
    FiniteLocallyFreeSheaf.rankAtStalk_sections L hU, hq_pt] at h1
  exact h1

/-- Rank of a finite biproduct of finite locally free sheaves is the sum of their ranks. -/
lemma rank_biproduct_eq_sum {S' : Scheme.{0}} {J : Type} [Fintype J]
    (F : J → FiniteLocallyFreeSheaf S') (x : S') :
    (⨁ F).rank x = ∑ i : J, (F i).rank x := by
  classical
  refine Fintype.induction_empty_option (P := fun α _ ↦
    ∀ G' : α → FiniteLocallyFreeSheaf S', (⨁ G').rank x = ∑ i : α, (G' i).rank x) ?_ ?_ ?_ J F
  · intro α β _ eqv ih G'
    let _ := Fintype.ofEquiv β eqv.symm
    have h := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso (biproduct.reindex eqv G').symm)) x
    rw [h, ih (G' ∘ eqv)]
    exact Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)
  · intro G'
    have h0 : (⨁ G').rank x = (FiniteLocallyFreeSheaf.free S' PEmpty).rank x := by
      have hz1 : IsZero (⨁ G') := (Limits.IsZero.iff_id_eq_zero _).mpr
        (by apply biproduct.hom_ext; intro i; exact i.elim)
      have hz2 : IsZero (FiniteLocallyFreeSheaf.free S' PEmpty).obj :=
        (Limits.IsZero.iff_id_eq_zero _).mpr
          ((SheafOfModules.isColimitFreeCofan (R := S'.ringCatSheaf) PEmpty).hom_ext fun ⟨i⟩ ↦ i.elim)
      exact DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
        (((Scheme.Modules.isFiniteLocallyFree S').ι.map_isZero hz1).iso hz2)) x
    rw [h0, FiniteLocallyFreeSheaf.rank_free_apply, Fintype.sum_empty, Nat.card_eq_fintype_card,
      Fintype.card_pempty]
  · intro α _ ih G'
    let eOpt : (⨁ G') ≅ G' none ⊞ (⨁ fun a : α ↦ G' (some a)) :=
      { hom := biprod.lift (biproduct.π G' none) (biproduct.lift fun a ↦ biproduct.π G' (some a))
        inv := biprod.desc (biproduct.ι G' none) (biproduct.desc fun a ↦ biproduct.ι G' (some a))
        hom_inv_id := by
          apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
          rw [Category.comp_id, ← Category.assoc, Category.assoc _ (biprod.lift _ _),
            biprod.lift_desc, Preadditive.comp_add, Preadditive.add_comp]
          cases i with
          | none =>
            have h0 : biproduct.ι G' none ≫ biproduct.lift (fun a ↦ biproduct.π G' (some a)) = 0 := by
              apply biproduct.hom_ext; intro a; simp
            rw [← Category.assoc (biproduct.ι G' none) (biproduct.lift _),
              h0, zero_comp, zero_comp, add_zero, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]
          | some a =>
            have h0 : biproduct.ι G' (some a) ≫ biproduct.π G' none = 0 := by simp
            rw [← Category.assoc (biproduct.ι G' (some a)) (biproduct.π G' none),
              h0, zero_comp, zero_comp, zero_add]
            have h1 : biproduct.ι G' (some a) ≫ biproduct.lift (fun c ↦ biproduct.π G' (some c)) =
                biproduct.ι (fun c ↦ G' (some c)) a := by
              apply biproduct.hom_ext; intro c; by_cases hac : a = c
              · subst hac; simp
              · simp [hac]
            rw [← Category.assoc (biproduct.ι G' (some a)) (biproduct.lift _), h1, biproduct.ι_desc]
        inv_hom_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext
          · simp
          · apply biproduct.hom_ext; intro a; simp
          · apply biproduct.hom_ext'; intro a; simp
          · apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
            by_cases hab : a = b
            · subst hab; simp
            · simp [hab] }
    have h := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso eOpt)) x
    rw [h, FiniteLocallyFreeSheaf.rank_biprod_apply, ih, Fintype.sum_option]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
