module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.ConstTerm.LevelCoverUnr
public import TauCeti.AlgebraicGeometry.Modules.DisjointGlue
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Flat Base Change of Invariant Opens, `SheafLinearization`, and Disjoint-Open Invertible Gluing

Unconditional scheme- and sheaf-theoretic transfer primitives for building `S7HodgeSheafOData` on
`L.Y' = pullback C.sY' gUnr` from per-orbit `O_glob`-level data:
1. `isInvariant_preimage_pullbackAutAction`: preimages of invariant opens are invariant under
   `pullbackAutAction`.
2. `dense_preimage_of_flat_noetherian` and `two_le_coheight_preimage_of_flat`: density and
   codimension `≥ 2` of the complement transfer along any flat morphism of locally Noetherian
   schemes.
3. `SheafLinearization.pullback` and `SheafLinearization.transport`: pullback along an equivariant
   scheme morphism and transport along a module isomorphism.
4. `isInvertible_disjointGlue` and `invertibleSheafDisjointGlue`: glues invertible sheaves across
   pairwise disjoint opens covering a scheme.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open scoped Function

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FlatOpenTransfer

/-- Preimage of a `σX`-invariant open along `pullback.fst sX g` is invariant under
`pullbackAutAction g σX hσX`. -/
theorem isInvariant_preimage_pullbackAutAction {X S S' : Scheme.{0}} {sX : X ⟶ S} (g : S' ⟶ S)
    {G : Type} [Group G] (σX : G →* Aut X) (hσX : ∀ a : G, (σX a).asIso.hom ≫ sX = sX)
    {U : X.Opens} (hU : U.IsInvariant σX) :
    (pullback.fst sX g ⁻¹ᵁ U).IsInvariant (pullbackAutAction (sX := sX) g σX hσX) := by
  refine Scheme.Opens.isInvariant_iff.mpr fun a ↦ SetLike.ext fun y ↦ ?_
  change (pullback.fst sX g) ((pullbackAutAction (sX := sX) g σX hσX a).asIso.hom y) ∈ U ↔
    pullback.fst sX g y ∈ U
  have hfst : (pullbackAutAction (sX := sX) g σX hσX a).asIso.hom ≫ pullback.fst sX g =
      pullback.fst sX g ≫ (σX a).asIso.hom :=
    pullback.lift_fst _ _ _
  rw [← Scheme.Hom.comp_apply, hfst, Scheme.Hom.comp_apply]
  exact hU.apply_mem_iff a

private lemma mem_dense_open_of_coheight_zero {X : Scheme.{0}} [IsLocallyNoetherian X]
    {U : X.Opens} (hU : Dense (U : Set X)) {z : X} (hz : Order.coheight z = 0) : z ∈ U := by
  classical
  by_contra hzU
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsOpenImmersion hV.fromSpec := by rw [← hV.isoSpec_inv_ι]; infer_instance
  let q : PrimeSpectrum Γ(X, V) := hV.primeIdealOf ⟨z, hzV⟩
  have hfq : hV.fromSpec q = z := hV.fromSpec_primeIdealOf ⟨z, hzV⟩
  have hq_min : q.asIdeal ∈ minimalPrimes Γ(X, V) := by
    refine ⟨⟨q.isPrime, bot_le⟩, fun p ⟨hp, _⟩ hpq ↦ ?_⟩
    let p' : PrimeSpectrum Γ(X, V) := ⟨p, hp⟩
    have hsp : hV.fromSpec p' ⤳ hV.fromSpec q :=
      ((PrimeSpectrum.le_iff_specializes p' q).mp hpq).map hV.fromSpec.continuous
    rw [hfq] at hsp
    have heq : hV.fromSpec p' = z := by
      by_contra hne
      have hlt : z < hV.fromSpec p' :=
        lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp, fun hle ↦
          hne (Specializes.antisymm hsp (Scheme.le_iff_specializes.mp hle)).eq⟩
      let l : LTSeries X := ⟨1, ![z, hV.fromSpec p'], fun i ↦ by fin_cases i; exact hlt⟩
      have h1 : (1 : ℕ∞) ≤ Order.coheight z := Order.length_le_coheight_head (p := l)
      rw [hz] at h1; exact not_lt_of_ge h1 (by simp)
    have hqp : p' = q := hV.fromSpec.isOpenEmbedding.injective (heq.trans hfq.symm)
    exact (congrArg PrimeSpectrum.asIdeal hqp).ge
  let S : Finset (Ideal Γ(X, V)) :=
    (minimalPrimes.finite_of_isNoetherianRing Γ(X, V)).toFinset.erase q.asIdeal
  have hex : ∀ p : S, ∃ g : Γ(X, V), g ∈ p.1 ∧ g ∉ q.asIdeal := fun p ↦ by
    have hp_min : p.1 ∈ minimalPrimes Γ(X, V) :=
      (minimalPrimes.finite_of_isNoetherianRing Γ(X, V)).mem_toFinset.mp (Finset.mem_of_mem_erase p.2)
    have hnot : ¬ p.1 ≤ q.asIdeal := fun hle ↦
      (Finset.mem_erase.mp p.2).1 (le_antisymm (hq_min.2 ⟨hp_min.1.1, bot_le⟩ hle) hle).symm
    exact Set.not_subset.mp hnot
  choose g hg_mem hg_not using hex
  let f : Γ(X, V) := ∏ p : S, g p
  have hf_not_q : f ∉ q.asIdeal := by
    intro hfq'
    obtain ⟨p, -, hgp⟩ := (Ideal.IsPrime.prod_mem_iff (p := q.asIdeal)).mp hfq'
    exact hg_not p hgp
  let W : X.Opens := X.basicOpen f
  have hzW : z ∈ W := by
    rw [← hfq]
    exact (SetLike.ext_iff.mp (hV.fromSpec_preimage_basicOpen f) q).mpr hf_not_q
  obtain ⟨y, hyW, hyU⟩ := hU.inter_open_nonempty (W : Set X) W.isOpen ⟨z, hzW⟩
  have hyV : y ∈ V := X.basicOpen_le f hyW
  let r : PrimeSpectrum Γ(X, V) := hV.primeIdealOf ⟨y, hyV⟩
  have hfr : hV.fromSpec r = y := hV.fromSpec_primeIdealOf ⟨y, hyV⟩
  have hrW : r ∈ hV.fromSpec ⁻¹ᵁ W := by
    change hV.fromSpec r ∈ W; rwa [hfr]
  have hf_not_r : f ∉ r.asIdeal :=
    (SetLike.ext_iff.mp (hV.fromSpec_preimage_basicOpen f) r).mp hrW
  obtain ⟨m, hm_min, hmr⟩ := Ideal.exists_minimalPrimes_le (J := r.asIdeal) bot_le
  have hm_eq : m = q.asIdeal := by
    by_contra hne
    have hmS : m ∈ S := Finset.mem_erase.mpr
      ⟨hne, (minimalPrimes.finite_of_isNoetherianRing Γ(X, V)).mem_toFinset.mpr hm_min⟩
    have hfm : f ∈ m := by
      have hprod : f = g ⟨m, hmS⟩ * ∏ p ∈ Finset.univ.erase ⟨m, hmS⟩, g p :=
        (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ⟨m, hmS⟩)).symm
      rw [hprod]
      exact m.mul_mem_right _ (hg_mem ⟨m, hmS⟩)
    exact hf_not_r (hmr hfm)
  have hsp : z ⤳ y := by
    rw [← hfq, ← hfr]
    have hqr : q ≤ r := show q.asIdeal ≤ r.asIdeal from hm_eq ▸ hmr
    exact ((PrimeSpectrum.le_iff_specializes q r).mp hqr).map hV.fromSpec.continuous
  exact hzU (hsp.mem_open U.isOpen hyU)

/-- Density of an open subscheme transfers along any flat morphism of locally Noetherian schemes. -/
theorem dense_preimage_of_flat_noetherian {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : Y ⟶ X) [Flat f] {U : X.Opens} (hU : Dense (U : Set X)) :
    Dense ((f ⁻¹ᵁ U : Y.Opens) : Set Y) := by
  rw [dense_iff_inter_open]
  intro W hW_open ⟨y, hyW⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyW hW_open
  have : IsOpenImmersion hV.fromSpec := by rw [← hV.isoSpec_inv_ι]; infer_instance
  let q : PrimeSpectrum Γ(Y, V) := hV.primeIdealOf ⟨y, hyV⟩
  obtain ⟨m, hm_min, _⟩ := Ideal.exists_minimalPrimes_le (J := q.asIdeal) bot_le
  let m' : PrimeSpectrum Γ(Y, V) := ⟨m, hm_min.1.1⟩
  let η : Y := hV.fromSpec m'
  have hηV : η ∈ V := by
    change hV.fromSpec m' ∈ (V : Set Y); rw [← hV.range_fromSpec]; exact ⟨m', rfl⟩
  have hcoη : Order.coheight η = 0 := by
    refine le_antisymm (Order.coheight_le fun l hl ↦ ?_) bot_le
    by_contra hpos
    have h1 : 0 < l.length := by
      have : (l.length : ℕ∞) ≠ 0 := fun h0 ↦ hpos (by rw [h0])
      exact Nat.pos_of_ne_zero (by exact_mod_cast this)
    have hlt : η < l ⟨1, by omega⟩ := hl ▸ l.step ⟨0, h1⟩
    have hsp : l ⟨1, by omega⟩ ⤳ η := Scheme.le_iff_specializes.mp hlt.le
    have hxV : l ⟨1, by omega⟩ ∈ V := hsp.mem_open V.isOpen hηV
    let p : PrimeSpectrum Γ(Y, V) := hV.primeIdealOf ⟨l ⟨1, by omega⟩, hxV⟩
    have hfp : hV.fromSpec p = l ⟨1, by omega⟩ := hV.fromSpec_primeIdealOf ⟨l ⟨1, by omega⟩, hxV⟩
    have hp_le : p.asIdeal ≤ m :=
      (PrimeSpectrum.le_iff_specializes p m').mpr
        (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by rwa [hfp]))
    have hpm : p.asIdeal = m := le_antisymm hp_le (hm_min.2 ⟨p.isPrime, bot_le⟩ hp_le)
    exact hlt.ne (congrArg hV.fromSpec (PrimeSpectrum.ext hpm.symm) |>.trans hfp)
  have hcofη : Order.coheight (f η) = 0 :=
    le_antisymm (((Flat.generalizingMap f).coheight_apply_le_coheight f.continuous η).trans hcoη.le)
      bot_le
  exact ⟨η, hVW hηV, mem_dense_open_of_coheight_zero hU hcofη⟩

/-- Boundary codimension `≥ 2` transfers along any flat morphism of schemes. -/
theorem two_le_coheight_preimage_of_flat {X Y : Scheme.{0}} (f : Y ⟶ X) [Flat f]
    {U : X.Opens} (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) :
    ∀ y ∉ f ⁻¹ᵁ U, 2 ≤ Order.coheight y := fun y hy ↦
  (hcodim (f y) hy).trans ((Flat.generalizingMap f).coheight_apply_le_coheight f.continuous y)

end FlatOpenTransfer

section LinearizationPullback

/-- Pulls back a `G`-linearization `L` on `ℳ : U.Modules` along any `G`-equivariant scheme
morphism `f : U' ⟶ U`. -/
def SheafLinearization.pullback {U U' : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {σU' : G →* Aut U'} {ℳ : U.Modules}
    (L : SheafLinearization σU ℳ) (f : U' ⟶ U)
    (hf : ∀ g : G, (σU' g).asIso.hom ≫ f = f ≫ (σU g).asIso.hom) :
    SheafLinearization σU' ((Scheme.Modules.pullback f).obj ℳ) where
  β g :=
    (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (hf g⁻¹))).hom.app ℳ ≫
      (Scheme.Modules.pullback f).map (L.β g)
  hβ_one := by
    rw [L.hβ_one]
    simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
      f (aut_inv_one_hom σU) ℳ]
    rw [← Scheme.Modules.pullbackComp_id_hom f ℳ]
    rw [Iso.inv_hom_id_app_assoc]
    have hcongr : (Scheme.Modules.pullbackCongr (hf 1⁻¹)).hom.app ℳ ≫
        eqToHom (by rw [aut_inv_one_hom σU]) ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app ℳ =
        (Scheme.Modules.pullbackCongr (by rw [aut_inv_one_hom σU', Category.id_comp])).hom.app ℳ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hcongr, ← cancel_epi ((Scheme.Modules.pullbackCongr (aut_inv_one_hom σU')).inv.app _),
      Iso.inv_hom_id_app_assoc, ← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 U') f).inv.app ℳ),
      Scheme.Modules.pseudofunctor_right_unitality_app f ℳ]
    have hstep : (Scheme.Modules.pullbackCongr (aut_inv_one_hom σU')).inv.app _ ≫
        (Scheme.Modules.pullbackComp (σU' 1⁻¹).asIso.hom f).hom.app ℳ =
        (Scheme.Modules.pullbackComp (𝟙 U') f).hom.app ℳ ≫ eqToHom (by rw [aut_inv_one_hom σU']) := by
      simpa [Scheme.Modules.pullbackCongr] using
        Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app (aut_inv_one_hom σU').symm f ℳ
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr _).inv.app _), hstep, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  hβ_mul g₁ g₂ := by
    rw [L.hβ_mul g₁ g₂]
    simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
    have hnat_β2 : (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
          ((Scheme.Modules.pullback f).map (L.β g₂)) ≫
        (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app ℳ =
        (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom.app _ ≫
        (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app _ ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map (L.β g₂)) := by
      have h1 := ((Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom).naturality (L.β g₂)
      have h2 := ((Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom).naturality (L.β g₂)
      have h3 := ((Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv).naturality (L.β g₂)
      dsimp only [Functor.comp_map] at h1 h2 h3
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((Scheme.Modules.pullback _).map (L.β g₂)),
        h2, Category.assoc, h3]
    rw [show (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
          ((Scheme.Modules.pullback f).map (L.β g₂)) ≫
        (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app ℳ ≫
        (Scheme.Modules.pullback f).map (L.β g₁) =
        (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom.app _ ≫
        (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app _ ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map (L.β g₂)) ≫
        (Scheme.Modules.pullback f).map (L.β g₁) from by
      simpa only [Category.assoc] using congrArg (· ≫ (Scheme.Modules.pullback f).map (L.β g₁)) hnat_β2]
    clear hnat_β2
    have hL : (Scheme.Modules.pullbackComp (σU' (g₁ * g₂)⁻¹).asIso.hom f).hom.app ℳ ≫
          (Scheme.Modules.pullbackCongr (hf (g₁ * g₂)⁻¹)).hom.app ℳ ≫
          (Scheme.Modules.pullbackComp f (σU (g₁ * g₂)⁻¹).asIso.hom).inv.app ℳ ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g₁ g₂)).hom.app ℳ) ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullbackComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).inv.app ℳ) =
        (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU' g₁ g₂)).hom.app _ ≫
          (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom (σU' g₂⁻¹).asIso.hom).inv.app _ ≫
          (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
            ((Scheme.Modules.pullbackComp (σU' g₂⁻¹).asIso.hom f).hom.app ℳ) ≫
          (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
            ((Scheme.Modules.pullbackCongr (hf g₂⁻¹)).hom.app ℳ) ≫
          (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
            ((Scheme.Modules.pullbackComp f (σU g₂⁻¹).asIso.hom).inv.app ℳ) ≫
          (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom.app _ ≫
          (Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom.app _ ≫
          (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app _ := by
      rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
        f (aut_inv_mul_hom σU g₁ g₂) ℳ,
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
        f (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom ℳ]
      have hr1 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
        (σU' g₁⁻¹).asIso.hom f (σU g₂⁻¹).asIso.hom (hf g₁⁻¹) ℳ
      have hr2 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app
        (σU' g₁⁻¹).asIso.hom (σU' g₂⁻¹).asIso.hom f ℳ
      rw [show (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
            ((Scheme.Modules.pullbackComp f (σU g₂⁻¹).asIso.hom).inv.app ℳ) ≫
          (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom f).hom.app _ ≫
          (Scheme.Modules.pullbackCongr (hf g₁⁻¹)).hom.app _ ≫
          (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app _ =
          (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom (f ≫ (σU g₂⁻¹).asIso.hom)).hom.app ℳ ≫
          (Scheme.Modules.pullbackCongr
            (by rw [← hf g₁⁻¹, Category.assoc] :
              (σU' g₁⁻¹).asIso.hom ≫ f ≫ (σU g₂⁻¹).asIso.hom =
              (f ≫ (σU g₁⁻¹).asIso.hom) ≫ (σU g₂⁻¹).asIso.hom)).hom.app ℳ ≫
          (Scheme.Modules.pullbackComp (f ≫ (σU g₁⁻¹).asIso.hom) (σU g₂⁻¹).asIso.hom).inv.app ℳ ≫
          (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app _ from by
        simpa only [Category.assoc] using
          congrArg (· ≫ (Scheme.Modules.pullbackComp f (σU g₁⁻¹).asIso.hom).inv.app _) hr1.symm]
      have hcomm2 : (Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
            ((Scheme.Modules.pullbackCongr (hf g₂⁻¹)).hom.app ℳ) ≫
          (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom (f ≫ (σU g₂⁻¹).asIso.hom)).hom.app ℳ =
          (Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom ((σU' g₂⁻¹).asIso.hom ≫ f)).hom.app ℳ ≫
            eqToHom (by rw [hf g₂⁻¹]) := by
        rw [← cancel_epi ((Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom
          ((σU' g₂⁻¹).asIso.hom ≫ f)).inv.app ℳ)]
        simp only [Iso.inv_hom_id_app_assoc,
          Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc]
        exact (fun {a b : U' ⟶ U} (h : a = b) ↦ by subst h; simp) (hf g₂⁻¹)
      conv_rhs =>
        rw [← Category.assoc ((Scheme.Modules.pullback (σU' g₁⁻¹).asIso.hom).map
          ((Scheme.Modules.pullbackCongr (hf g₂⁻¹)).hom.app ℳ)), hcomm2, Category.assoc,
          ← Category.assoc ((Scheme.Modules.pullbackComp (σU' g₁⁻¹).asIso.hom
          (σU' g₂⁻¹).asIso.hom).inv.app _), hr2]
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
        rw [← Category.assoc ((Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU' g₁ g₂)).hom.app _),
          Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app]
      simp only [Category.assoc, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app,
        eqToHom_trans_assoc]
    simpa only [Category.assoc] using congrArg (· ≫ (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map (L.β g₂)) ≫
      (Scheme.Modules.pullback f).map (L.β g₁)) hL

/-- Transport a `SheafLinearization` along an isomorphism `e : ℳ ≅ 𝒩`. -/
def SheafLinearization.transport {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ 𝒩 : U.Modules} (L : SheafLinearization σU ℳ) (e : ℳ ≅ 𝒩) :
    SheafLinearization σU 𝒩 where
  β g := (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map e.inv ≫ L.β g ≫ e.hom
  hβ_one := by
    rw [L.hβ_one]
    have h1 := ((Scheme.Modules.pullbackCongr (aut_inv_one_hom σU)).hom).naturality e.inv
    have h2 := ((Scheme.Modules.pullbackId U).hom).naturality e.inv
    dsimp only [Functor.id_map] at h2
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback (𝟙 U)).map e.inv), h2,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  hβ_mul g₁ g₂ := by
    rw [L.hβ_mul g₁ g₂]
    simp only [Functor.map_comp, Category.assoc]
    have h1 := ((Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g₁ g₂)).hom).naturality e.inv
    have h2 := ((Scheme.Modules.pullbackComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).inv).naturality e.inv
    dsimp only [Functor.comp_map] at h2
    rw [← Category.assoc, h1, Category.assoc,
      ← Category.assoc ((Scheme.Modules.pullback _).map e.inv), h2, Category.assoc]
    congr 1; congr 1; congr 1
    rw [← Category.assoc ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map e.hom),
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end LinearizationPullback

section DisjointInvertibleGlue

/-- Gluing invertible sheaves across pairwise disjoint opens covering `X` yields an invertible
sheaf on `X`. -/
theorem isInvertible_disjointGlue {X : Scheme.{0}} {J : Type}
    (W : J → X.Opens) (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ j, W j = ⊤)
    (ω : ∀ j, InvertibleSheaf (W j).toScheme) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (disjointGlue W fun j ↦ (ω j).obj) := by
  classical
  have hcov_j : ∀ j, ∃ (ι : Type) (V : ι → (W j).toScheme.Opens),
      IsOpenCover V ∧ ∀ i, Nonempty (_root_.SheafOfModules.unit (V i : Scheme).ringCatSheaf ≅
        (ω j).obj.restrict (V i).ι) := fun j ↦
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover).mp (ω j).property
  choose ι V hV_cov hV_triv using hcov_j
  rw [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover]
  let idx := Σ j : J, ι j
  let U : idx → X.Opens := fun p ↦ ((V p.1 p.2).ι ≫ (W p.1).ι).opensRange
  have hU_cov : IsOpenCover U := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    have hx : x ∈ ⨆ j, W j := hcover ▸ TopologicalSpace.Opens.mem_top x
    obtain ⟨j, hxj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have hxj' : (⟨x, hxj⟩ : (W j).toScheme) ∈ ⨆ i, V j i :=
      (hV_cov j).iSup_eq_top ▸ TopologicalSpace.Opens.mem_top _
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxj'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j, i⟩, ⟨⟨⟨x, hxj⟩, hxi⟩, rfl⟩⟩
  refine ⟨idx, U, hU_cov, fun ⟨j, i⟩ ↦ ?_⟩
  let f : (V j i).toScheme ⟶ X := (V j i).ι ≫ (W j).ι
  have hrange : Set.range f.base = Set.range (U ⟨j, i⟩).ι.base := by
    rw [Scheme.Opens.range_ι]; rfl
  let e_open : (V j i).toScheme ≅ (U ⟨j, i⟩).toScheme :=
    IsOpenImmersion.isoOfRangeEq f (U ⟨j, i⟩).ι hrange
  have he_open : e_open.hom ≫ (U ⟨j, i⟩).ι = f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac f (U ⟨j, i⟩).ι hrange
  let M := disjointGlue W fun k ↦ (ω k).obj
  let h1 : _root_.SheafOfModules.unit (V j i : Scheme).ringCatSheaf ≅
      (ω j).obj.restrict (V j i).ι := (hV_triv j i).some
  let h2 : (ω j).obj.restrict (V j i).ι ≅ (M.restrict (W j).ι).restrict (V j i).ι :=
    (Scheme.Modules.restrictFunctor (V j i).ι).mapIso
      (restrictDisjointGlueIso (fun k ↦ (ω k).obj) hdisj j).symm
  let h3 : (M.restrict (W j).ι).restrict (V j i).ι ≅ M.restrict f :=
    (Scheme.Modules.restrictFunctorComp (V j i).ι (W j).ι).symm.app M
  let h4 : M.restrict f ≅ (M.restrict (U ⟨j, i⟩).ι).restrict e_open.hom :=
    (Scheme.Modules.restrictFunctorCongr he_open.symm).app M ≪≫
      (Scheme.Modules.restrictFunctorComp e_open.hom (U ⟨j, i⟩).ι).app M
  let isoV : _root_.SheafOfModules.unit (V j i : Scheme).ringCatSheaf ≅
      (M.restrict (U ⟨j, i⟩).ι).restrict e_open.hom :=
    h1 ≪≫ h2 ≪≫ h3 ≪≫ h4
  let isoU : _root_.SheafOfModules.unit (U ⟨j, i⟩ : Scheme).ringCatSheaf ≅
      M.restrict (U ⟨j, i⟩).ι :=
    ((Scheme.Modules.restrictFunctorIsoPullback e_open.inv).app
        (_root_.SheafOfModules.unit (V j i : Scheme).ringCatSheaf) ≪≫
      Scheme.Modules.pullbackObjUnitIso e_open.inv).symm ≪≫
      (Scheme.Modules.restrictFunctor e_open.inv).mapIso isoV ≪≫
      (Scheme.Modules.restrictFunctorComp e_open.inv e_open.hom).symm.app (M.restrict (U ⟨j, i⟩).ι) ≪≫
      (Scheme.Modules.restrictFunctorCongr e_open.inv_hom_id).app (M.restrict (U ⟨j, i⟩).ι) ≪≫
      Scheme.Modules.restrictFunctorId.app (M.restrict (U ⟨j, i⟩).ι)
  exact ⟨isoU⟩

/-- Glued `InvertibleSheaf X` from invertible sheaves on pairwise disjoint opens covering `X`. -/
def invertibleSheafDisjointGlue {X : Scheme.{0}} {J : Type}
    (W : J → X.Opens) (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ j, W j = ⊤)
    (ω : ∀ j, InvertibleSheaf (W j).toScheme) : InvertibleSheaf X :=
  ⟨disjointGlue W fun j ↦ (ω j).obj, isInvertible_disjointGlue W hdisj hcover ω⟩

end DisjointInvertibleGlue

end Lib.HilbertModularForms.Silliman.ConstTerm
