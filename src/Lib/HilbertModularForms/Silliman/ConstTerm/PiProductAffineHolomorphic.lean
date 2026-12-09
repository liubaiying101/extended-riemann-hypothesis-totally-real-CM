module

public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertModularForms.Geometry.Engine.PiAffineProd
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Affine Open Products and Holomorphicity in Finite Products and Closed Subschemes

General infrastructure for `ReducedClosure` schemes over `Spec R`:
1. `holomorphicAt_of_isClosedImmersion`: a complex family factoring through a closed immersion
   `i : X ↪ Y` is holomorphic at `w₀` as soon as `w ↦ φ w ≫ i` is holomorphic at `w₀`.
2. `isAffineOpen_pi_inf_opens`: for any finite family `Z : J → Over (Spec R)` and affine opens
   `U j ⊆ (Z j).left`, the intersection open `V := ⋂ j, (Pi.π Z j)⁻¹(U j) ⊆ (∏ᶜ Z).left` is affine
   and its ring of sections `Γ((∏ᶜ Z).left, V)` is generated as an `R`-algebra by the pullbacks of
   `Γ((Z j).left, U j)`.
3. `holomorphicAt_pi` and `holomorphicAt_of_isClosedImmersion_pi`: a complex family into `∏ᶜ Z`
   (or a closed subscheme thereof) over a fixed complex point `Spec ℂ ⟶ Spec R` is holomorphic at
   `w₀` as soon as every coordinate projection is holomorphic at `w₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits Over Topology
open Lib.HilbertModularForms.Geometry.Engine New New.PointFn

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section ClosedImmersionAndPiAffine

/-- A complex family into a closed subscheme `i : X ↪ Y` is holomorphic at `w₀` as soon as its
composition with `i` is holomorphic at `w₀`. -/
theorem holomorphicAt_of_isClosedImmersion {P : Type} [FinComplexSpace P] {X Y : Scheme.{0}}
    (i : X ⟶ Y) [IsClosedImmersion i] {φ : P → (Spec (.of ℂ) ⟶ X)} {w₀ : P}
    (h : HolomorphicAt (fun w ↦ φ w ≫ i) w₀) : HolomorphicAt φ w₀ := by
  obtain ⟨U, hU, hU₀⟩ := exists_isAffineOpen_landsIn (φ w₀ ≫ i)
  have hW_aff : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  have h_near : ∀ᶠ w in 𝓝 w₀, LandsIn (φ w) (i ⁻¹ᵁ U) :=
    (h (isRegularOn_ofSection (0 : Γ(Y, U))) hU₀).1.mono fun w hw ↦ landsIn_preimage.2 hw
  refine HasGermAt.of_affine hW_aff h_near fun s ↦ ?_
  obtain ⟨t, rfl⟩ := i.app_surjective U hU s
  have h_an := (h (isRegularOn_ofSection t) hU₀).2
  refine h_an.congr (h_near.mono fun w hw ↦ ?_)
  change ofSection t (.of ℂ) (φ w ≫ i) = ofSection (i.app U t) (.of ℂ) (φ w)
  rw [Scheme.Hom.app_eq_appLE, ofSection_appLE i le_rfl t hw]

private lemma mem_finsetInf_opens' {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (U : α → Z.Opens) (x : Z) : x ∈ s.inf U ↔ ∀ a ∈ s, x ∈ U a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, TopologicalSpace.Opens.mem_inf, ih]; simp

private lemma fromSpec_comp_over_eq {R : Type} [CommRing R] {X : Scheme.{0}}
    (s : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ s =
      Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appLE ⊤ U (fun _ _ ↦ trivial)) := by
  have htop : IsAffineOpen (⊤ : (Spec (.of R)).Opens) := isAffineOpen_top _
  have h1 := htop.SpecMap_appLE_fromSpec s hU (fun _ _ ↦ trivial)
  rw [← h1, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

/-- For a finite family `Z : J → Over (Spec R)` and affine opens `U j ⊆ (Z j).left`, the product
open `V := ⋂ j, (Pi.π Z j)⁻¹(U j)` in `(∏ᶜ Z).left` is affine and its ring of sections is generated
as an `R`-algebra by the pullbacks from `Γ((Z j).left, U j)`. -/
theorem isAffineOpen_pi_inf_opens {R J : Type} [CommRing R] [Fintype J]
    (Z : J → Over (Spec (.of R))) (U : ∀ j, (Z j).left.Opens) (hU : ∀ j, IsAffineOpen (U j)) :
    let V : (∏ᶜ Z).left.Opens := Finset.univ.inf fun j : J ↦ (Pi.π Z j).left ⁻¹ᵁ U j
    IsAffineOpen V ∧
      letI : Algebra R Γ((∏ᶜ Z).left, V) :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ Z).hom.appLE ⊤ V (fun _ _ ↦ trivial)).hom.toAlgebra
      Algebra.adjoin R (⋃ j : J, Set.range fun a : Γ((Z j).left, U j) ↦
        ((Pi.π Z j).left.appLE (U j) V
          (Finset.inf_le (f := fun k : J ↦ (Pi.π Z k).left ⁻¹ᵁ U k) (Finset.mem_univ j))) a) = ⊤ := by
  intro V
  let A (j : J) : Type := Γ((Z j).left, U j)
  let (j : J) : Algebra R (A j) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (Z j).hom.appLE ⊤ (U j) (fun _ _ ↦ trivial)).hom.toAlgebra
  let S_aff (j : J) : Over (Spec (.of R)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (A j))))
  let f_aff (j : J) : S_aff j ⟶ Z j :=
    Over.homMk (hU j).fromSpec (fromSpec_comp_over_eq (Z j).hom (hU j))
  let g_over : (∏ᶜ S_aff) ⟶ (∏ᶜ Z) := Pi.lift fun j ↦ Pi.π S_aff j ≫ f_aff j
  have hg_mem (x : (∏ᶜ S_aff).left) : g_over.left x ∈ V := by
    rw [mem_finsetInf_opens']
    intro j _
    change ((g_over ≫ Pi.π Z j).left) x ∈ U j
    have hπ : g_over ≫ Pi.π Z j = Pi.π S_aff j ≫ f_aff j := by simp [g_over]
    rw [hπ, Over.comp_left, Scheme.Hom.comp_apply, ← (hU j).opensRange_fromSpec]
    exact ⟨(Pi.π S_aff j).left x, rfl⟩
  let toV : (∏ᶜ S_aff).left ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι g_over.left (by
      rintro _ ⟨x, rfl⟩
      rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe, V.opensRange_ι]; exact hg_mem x)
  have htoV : toV ≫ V.ι = g_over.left := IsOpenImmersion.lift_fac V.ι g_over.left _
  let leg (j : J) : V.toScheme ⟶ (S_aff j).left :=
    IsOpenImmersion.lift (hU j).fromSpec (V.ι ≫ (Pi.π Z j).left) (by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe, (hU j).opensRange_fromSpec]
      exact (mem_finsetInf_opens' Finset.univ _ y).mp hy j (Finset.mem_univ j))
  have hleg (j : J) : leg j ≫ (hU j).fromSpec = V.ι ≫ (Pi.π Z j).left :=
    IsOpenImmersion.lift_fac (hU j).fromSpec _ _
  let fromV_over : Over.mk (V.ι ≫ (∏ᶜ Z).hom) ⟶ ∏ᶜ S_aff :=
    Pi.lift fun j ↦ Over.homMk (leg j) (by
      change leg j ≫ (S_aff j).hom = V.ι ≫ (∏ᶜ Z).hom
      rw [← (f_aff j).w, ← Category.assoc, show (f_aff j).left = (hU j).fromSpec from rfl,
        hleg j, Category.assoc, (Pi.π Z j).w])
  let toV_over : (∏ᶜ S_aff) ⟶ Over.mk (V.ι ≫ (∏ᶜ Z).hom) :=
    Over.homMk toV (by change toV ≫ V.ι ≫ (∏ᶜ Z).hom = _; rw [← Category.assoc, htoV, g_over.w])
  let eV : (∏ᶜ S_aff).left ≅ V.toScheme :=
    { hom := toV
      inv := fromV_over.left
      hom_inv_id := by
        change (toV_over ≫ fromV_over).left = Over.Hom.left (𝟙 (∏ᶜ S_aff))
        refine congrArg Over.Hom.left (Pi.hom_ext _ _ fun j ↦ Over.OverMorphism.ext ?_)
        have h1 : (toV_over ≫ fromV_over ≫ Pi.π S_aff j).left = toV ≫ leg j := by
          simp [toV_over, fromV_over]
        rw [Category.assoc, h1, Category.id_comp]
        refine (cancel_mono (hU j).fromSpec).1 ?_
        rw [Category.assoc, hleg j, ← Category.assoc, htoV]
        change (g_over ≫ Pi.π Z j).left = _; simp [g_over, f_aff]
      inv_hom_id := by
        refine (cancel_mono V.ι).1 ?_
        rw [Category.assoc, htoV, Category.id_comp]
        have hcomp : fromV_over ≫ g_over = Over.homMk V.ι rfl :=
          Pi.hom_ext _ _ fun j ↦ Over.OverMorphism.ext <| by
            have h1 : (fromV_over ≫ g_over ≫ Pi.π Z j).left = leg j ≫ (hU j).fromSpec := by
              simp [fromV_over, g_over, f_aff]
            rw [Category.assoc, h1, hleg j]; rfl
        exact congrArg Over.Hom.left hcomp }
  obtain ⟨haff_pi, hadj_pi⟩ := isAffine_and_adjoin_pi (R := R) (I := J) A
  have : IsIso eV.inv := Iso.isIso_inv eV
  have : IsIso eV.inv.appTop := Scheme.Γ.map_isIso eV.inv.op
  have haff_V : IsAffineOpen V := IsAffine.of_isIso eV.inv
  refine ⟨haff_V, ?_⟩
  let : Algebra R Γ((∏ᶜ Z).left, V) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ Z).hom.appLE ⊤ V (fun _ _ ↦ trivial)).hom.toAlgebra
  let : Algebra R Γ((∏ᶜ S_aff).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ S_aff).hom.appTop).hom.toAlgebra
  have hV_top : V.ι.appLE V ⊤ (by simp) ≫ V.topIso.hom = 𝟙 Γ((∏ᶜ Z).left, V) := by
    have hinv : V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by rw [V.ι_appLE]; rfl
    rw [hinv, Iso.inv_hom_id]
  let e_ring : Γ((∏ᶜ S_aff).left, ⊤) ≃ₐ[R] Γ((∏ᶜ Z).left, V) :=
    AlgEquiv.ofBijective
      { toRingHom := (eV.inv.appTop ≫ V.topIso.hom).hom
        commutes' := fun r ↦ by
          have hc : ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ S_aff).hom.appTop) ≫
              eV.inv.appTop ≫ V.topIso.hom =
              (Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ Z).hom.appLE ⊤ V (fun _ _ ↦ trivial) := by
            rw [Category.assoc, ← Category.assoc (∏ᶜ S_aff).hom.appTop, ← Scheme.Hom.comp_appTop,
              show eV.inv ≫ (∏ᶜ S_aff).hom = V.ι ≫ (∏ᶜ Z).hom from fromV_over.w]
            have h2 : (V.ι ≫ (∏ᶜ Z).hom).appTop ≫ V.topIso.hom =
                (∏ᶜ Z).hom.appLE ⊤ V (fun _ _ ↦ trivial) := by
              rw [show (V.ι ≫ (∏ᶜ Z).hom).appTop = (V.ι ≫ (∏ᶜ Z).hom).appLE ⊤ ⊤ (fun _ _ ↦ trivial)
                by simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.appTop],
                ← Scheme.Hom.appLE_comp_appLE V.ι (∏ᶜ Z).hom ⊤ V ⊤ (fun _ _ ↦ trivial) (by simp),
                Category.assoc, hV_top, Category.comp_id]
            rw [h2]
          exact congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hc }
      (ConcreteCategory.bijective_of_isIso (eV.inv.appTop ≫ V.topIso.hom))
  refine top_unique fun x _ ↦ ?_
  have hy : e_ring.symm x ∈ Algebra.adjoin R (⋃ j : J, Set.range fun a : A j ↦
      ((Scheme.ΓSpecIso (.of (A j))).inv ≫ (Pi.π S_aff j).left.appTop).hom a) :=
    hadj_pi ▸ trivial
  have hx : x ∈ Algebra.adjoin R (e_ring.toAlgHom '' (⋃ j : J, Set.range fun a : A j ↦
      ((Scheme.ΓSpecIso (.of (A j))).inv ≫ (Pi.π S_aff j).left.appTop).hom a)) := by
    rw [← AlgHom.map_adjoin]; exact ⟨e_ring.symm x, hy, e_ring.apply_symm_apply x⟩
  refine Algebra.adjoin_le ?_ hx
  rintro _ ⟨_, hj, rfl⟩
  obtain ⟨j, ⟨a, rfl⟩⟩ := Set.mem_iUnion.mp hj
  refine Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨j, ⟨a, ?_⟩⟩)
  have hcomp_leg : eV.inv ≫ (Pi.π S_aff j).left = leg j := by
    change (fromV_over ≫ Pi.π S_aff j).left = _; simp [fromV_over]
  have h_app : ((Pi.π Z j).left.appLE (U j) V
        (Finset.inf_le (f := fun k : J ↦ (Pi.π Z k).left ⁻¹ᵁ U k) (Finset.mem_univ j))) =
      ((Scheme.ΓSpecIso (.of (A j))).inv ≫ (Pi.π S_aff j).left.appTop) ≫
        eV.inv.appTop ≫ V.topIso.hom := by
    have h1 : (hU j).fromSpec.appLE (U j) ⊤ (by rw [(hU j).fromSpec_preimage_self]) =
        (Scheme.ΓSpecIso (.of (A j))).inv := by
      rw [Scheme.Hom.appLE, (hU j).fromSpec_app_self, Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← op_comp, show homOfLE _ ≫ eqToHom _ = 𝟙 (⊤ : (Spec Γ((Z j).left, U j)).Opens) from
          Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    have hleg_top : (leg j).appTop = (leg j).appLE ⊤ ⊤ (by simp) := by
      simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    have hleg_app : (leg j ≫ (hU j).fromSpec).appLE (U j) ⊤
        (by rw [hleg j, Scheme.Hom.comp_preimage]; intro x _; exact (mem_finsetInf_opens' Finset.univ _ x.1).mp x.2 j (Finset.mem_univ j)) =
        (V.ι ≫ (Pi.π Z j).left).appLE (U j) ⊤
          (by rw [Scheme.Hom.comp_preimage]; intro x _; exact (mem_finsetInf_opens' Finset.univ _ x.1).mp x.2 j (Finset.mem_univ j)) := by
      congr 1; exact hleg j
    rw [Category.assoc, ← Category.assoc (Pi.π S_aff j).left.appTop, ← Scheme.Hom.comp_appTop,
      hcomp_leg, ← h1, hleg_top, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE (leg j) (hU j).fromSpec (U j) ⊤ ⊤
        (by rw [(hU j).fromSpec_preimage_self]) (by simp),
      hleg_app,
      ← Scheme.Hom.appLE_comp_appLE V.ι (Pi.π Z j).left (U j) V ⊤
        (Finset.inf_le (f := fun k : J ↦ (Pi.π Z k).left ⁻¹ᵁ U k) (Finset.mem_univ j)) (by simp),
      Category.assoc, hV_top, Category.comp_id]
  exact congrArg (fun f : CommRingCat.of (A j) ⟶ _ ↦ f.hom a) h_app

/-- A complex family into a finite product `∏ᶜ Z` over `Spec R` (lying over a fixed complex point
`Spec ℂ ⟶ Spec R`) is holomorphic at `w₀` as soon as each coordinate projection is holomorphic. -/
theorem holomorphicAt_pi {P R J : Type} [FinComplexSpace P] [CommRing R] [Fintype J]
    (ι : R →+* ℂ) (Z : J → Over (Spec (.of R))) {φ : P → (Spec (.of ℂ) ⟶ (∏ᶜ Z).left)} {w₀ : P}
    (h_over : ∀ w : P, φ w ≫ (∏ᶜ Z).hom = Spec.map (CommRingCat.ofHom ι))
    (h_proj : ∀ j : J, HolomorphicAt (fun w ↦ φ w ≫ (Pi.π Z j).left) w₀) :
    HolomorphicAt φ w₀ := by
  choose U hU hU₀ using fun j : J ↦ exists_isAffineOpen_landsIn (φ w₀ ≫ (Pi.π Z j).left)
  obtain ⟨hV_aff, hV_adj⟩ := isAffineOpen_pi_inf_opens Z U hU
  let V : (∏ᶜ Z).left.Opens := Finset.univ.inf fun j : J ↦ (Pi.π Z j).left ⁻¹ᵁ U j
  have h_near_j (j : J) : ∀ᶠ w in 𝓝 w₀, LandsIn (φ w) ((Pi.π Z j).left ⁻¹ᵁ U j) :=
    (h_proj j (isRegularOn_ofSection (0 : Γ((Z j).left, U j))) (hU₀ j)).1.mono
      fun w hw ↦ landsIn_preimage.2 hw
  have h_near : ∀ᶠ w in 𝓝 w₀, LandsIn (φ w) V :=
    (Filter.eventually_all.mpr h_near_j).mono fun w hw x _ ↦
      (mem_finsetInf_opens' Finset.univ _ _).mpr fun j _ ↦ hw j trivial
  let : Algebra R Γ((∏ᶜ Z).left, V) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ Z).hom.appLE ⊤ V (fun _ _ ↦ trivial)).hom.toAlgebra
  refine HasGermAt.of_affine hV_aff h_near fun s ↦ ?_
  have hs : s ∈ Algebra.adjoin R (⋃ j : J, Set.range fun a : Γ((Z j).left, U j) ↦
      ((Pi.π Z j).left.appLE (U j) V
        (Finset.inf_le (f := fun k : J ↦ (Pi.π Z k).left ⁻¹ᵁ U k) (Finset.mem_univ j))) a) :=
    hV_adj ▸ trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
  · rintro _ hx
    obtain ⟨j, ⟨a, rfl⟩⟩ := Set.mem_iUnion.mp hx
    refine (h_proj j (isRegularOn_ofSection a) (hU₀ j)).2.congr (h_near.mono fun w hw ↦ ?_)
    exact (ofSection_appLE (Pi.π Z j).left
      (Finset.inf_le (f := fun k : J ↦ (Pi.π Z k).left ⁻¹ᵁ U k) (Finset.mem_univ j)) a hw).symm
  · intro r
    refine analyticAt_const (v := ι r).congr (h_near.mono fun w hw ↦ ?_)
    change ι r = ofSection ((∏ᶜ Z).hom.appLE ⊤ V (fun _ _ ↦ trivial)
      ((Scheme.ΓSpecIso (.of R)).inv r)) (.of ℂ) (φ w)
    rw [ofSection_appLE (∏ᶜ Z).hom (W := V) (U := ⊤) (fun _ _ ↦ trivial) _ hw,
      h_over w, ofSection_ΓSpecIso_inv]
    rfl
  · intro x y _ _ hx hy
    exact (hx.add hy).congr (h_near.mono fun w hw ↦ by
      simp [ofSection_eq hw])
  · intro x y _ _ hx hy
    exact (hx.mul hy).congr (h_near.mono fun w hw ↦ by
      simp [ofSection_eq hw])

/-- A complex family into a closed subscheme `i : W ↪ ∏ᶜ Z` over `Spec R` is holomorphic at `w₀`
as soon as each coordinate projection `φ · ≫ (i ≫ Pi.π Z j).left` is holomorphic at `w₀`. -/
theorem holomorphicAt_of_isClosedImmersion_pi {P R J : Type} [FinComplexSpace P] [CommRing R]
    [Fintype J] (ι : R →+* ℂ) {Z : J → Over (Spec (.of R))} {W : Over (Spec (.of R))}
    (i : W ⟶ ∏ᶜ Z) [IsClosedImmersion i.left] {φ : P → (Spec (.of ℂ) ⟶ W.left)} {w₀ : P}
    (h_over : ∀ w : P, φ w ≫ W.hom = Spec.map (CommRingCat.ofHom ι))
    (h_proj : ∀ j : J, HolomorphicAt (fun w ↦ φ w ≫ (i ≫ Pi.π Z j).left) w₀) :
    HolomorphicAt φ w₀ :=
  holomorphicAt_of_isClosedImmersion i.left <|
    holomorphicAt_pi ι Z
      (fun w ↦ by rw [Category.assoc, i.w, h_over w])
      (fun j ↦ by simpa only [Over.comp_left, Category.assoc] using h_proj j)

end ClosedImmersionAndPiAffine

end Lib.HilbertModularForms.Silliman.ConstTerm
