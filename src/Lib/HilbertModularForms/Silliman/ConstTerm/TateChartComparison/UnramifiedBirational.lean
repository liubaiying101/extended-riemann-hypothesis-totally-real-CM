module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConstAux
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.MinCompactDataProps
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.HodgeThetaIsoInst
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.HolomorphicDivAux
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Birational `IsIso` Locus & Canonical `ℂ`-Point Lifts on `unramifiedCurve U c`

1. Proves `IsIntegral (U.G.X c).U_ab.toScheme` and `IsIntegral (augMinCompactOpen ...)`.
2. Exhibits an open locus `W_bir = (rmAugNullMapToC0 _)⁻¹ᵁ (C0.basicOpen b_bir)` inside
   `(U.G.X c).U_ab.toScheme` over which `finiteToAbelianOfRmMinCompactAug` restricts to an `IsIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section IntegralityHelpers

private lemma exists_nonzero_constCoeff_eval₂_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial R] [IsDomain S] (f : R →+* S) {s : S} (hs : s ≠ 0) (hs_int : f.IsIntegralElem s) :
    ∃ Q : Polynomial R, Q.coeff 0 ≠ 0 ∧ Polynomial.eval₂ f s Q = 0 := by
  obtain ⟨P, hP_monic, hPs⟩ := hs_int
  have hind : ∀ (d : ℕ) (Q : Polynomial R), Q.natDegree ≤ d → Q ≠ 0 →
      Polynomial.eval₂ f s Q = 0 →
      ∃ Q' : Polynomial R, Q'.coeff 0 ≠ 0 ∧ Polynomial.eval₂ f s Q' = 0 := by
    intro d
    induction d with
    | zero =>
      intro Q hQd hQ0 hQs
      refine ⟨Q, fun hc0 ↦ hQ0 ?_, hQs⟩
      exact (Polynomial.eq_C_of_natDegree_le_zero hQd).trans (by simp [hc0])
    | succ d ih =>
      intro Q hQd hQ0 hQs
      by_cases hc0 : Q.coeff 0 ≠ 0
      · exact ⟨Q, hc0, hQs⟩
      · push Not at hc0
        let Q₁ := Q.divX
        have hQ_eq : Q = Q₁ * Polynomial.X := by
          have := Polynomial.divX_mul_X_add Q
          rw [hc0, map_zero, add_zero] at this
          exact this.symm
        have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ hQ0 (by simp [hQ_eq, h0])
        have hQ₁d : Q₁.natDegree ≤ d := by
          have hdeg : Q.natDegree = Q₁.natDegree + 1 := by
            rw [hQ_eq, Polynomial.natDegree_mul_X hQ₁0]
          omega
        have hQ₁s : Polynomial.eval₂ f s Q₁ = 0 := by
          have hmul : Polynomial.eval₂ f s Q₁ * s = 0 := by
            simpa [hQ_eq, Polynomial.eval₂_mul, Polynomial.eval₂_X] using hQs
          exact (mul_eq_zero.mp hmul).resolve_right hs
        exact ih Q₁ hQ₁d hQ₁0 hQ₁s
  exact hind P.natDegree P le_rfl hP_monic.ne_zero hPs

lemma hom_injective_of_integral_domain {R S K : Type*} [CommRing R] [CommRing S]
    [CommRing K] [IsDomain R] [IsDomain S] (f : R →+* S) (g : S →+* K)
    (hf_int : f.IsIntegral) (hgf_inj : Function.Injective (g.comp f)) :
    Function.Injective g := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro s hs
  rw [Ideal.mem_bot]
  by_contra hs0
  obtain ⟨Q, hQ0, hQs⟩ := exists_nonzero_constCoeff_eval₂_eq_zero f hs0 (hf_int s)
  have hg0 : g (Polynomial.eval₂ f s Q) = 0 := by rw [hQs, map_zero]
  have hQ_eq : Q = Q.divX * Polynomial.X + Polynomial.C (Q.coeff 0) :=
    (Polynomial.divX_mul_X_add Q).symm
  rw [hQ_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_add, map_mul, RingHom.mem_ker.mp hs, mul_zero, zero_add] at hg0
  have hgf0 : (g.comp f) (Q.coeff 0) = (g.comp f) 0 := by
    rw [RingHom.comp_apply, hg0, map_zero]
  exact hQ0 (hgf_inj hgf0)

lemma exists_nonzero_mul_mem_range_of_integral {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial R] [IsDomain S] (f : R →+* S) (hf_int : f.IsIntegral)
    {d : S} (hd : d ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∃ q : S, f c = d * q := by
  obtain ⟨Q, hQ0, hQd⟩ := exists_nonzero_constCoeff_eval₂_eq_zero f hd (hf_int d)
  have hQ_eq : Q = Q.divX * Polynomial.X + Polynomial.C (Q.coeff 0) :=
    (Polynomial.divX_mul_X_add Q).symm
  rw [hQ_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hQd
  refine ⟨Q.coeff 0, hQ0, -Polynomial.eval₂ f d Q.divX, ?_⟩
  linear_combination hQd

lemma exists_clear_denom_of_finite {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [IsDomain R] [IsDomain S] (f : R →+* S) (hfin : f.Finite)
    [Algebra R K] [IsFractionRing R K] (sK : S →+* K) (hsK_inj : Function.Injective sK)
    (hcomm : sK.comp f = algebraMap R K) :
    ∃ d : R, d ≠ 0 ∧ ∀ y : S, ∃ r : R, f d * y = f r := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Module.Finite R S := hfin
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := S)
  have hx (x : t) : ∃ (a_x d_x : R), d_x ≠ 0 ∧ f d_x * x.1 = f a_x := by
    obtain ⟨⟨a_x, s⟩, hx_eq⟩ := IsLocalization.surj (nonZeroDivisors R) (sK x.1)
    have hd0 : (s : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    have hmul : sK (f (s : R) * x.1) = sK (f a_x) := by
      rw [map_mul, ← RingHom.comp_apply sK f, hcomm, ← RingHom.comp_apply sK f, hcomm,
        mul_comm, hx_eq]
    exact ⟨a_x, s, hd0, hsK_inj hmul⟩
  choose a_x d_x hd_ne hd_eq using hx
  let d : R := ∏ x : t, d_x x
  have hd_prod_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd_ne x
  refine ⟨d, hd_prod_ne, fun y ↦ ?_⟩
  have hy : y ∈ Submodule.span R (t : Set S) := ht.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun z _ ↦ ∃ r : R, f d * z = f r)
    (fun z hz ↦ ?_) ⟨0, by simp⟩
    (fun u v _ _ ⟨ru, hu⟩ ⟨rv, hv⟩ ↦ ⟨ru + rv, by rw [mul_add, hu, hv, map_add]⟩)
    (fun c u _ ⟨ru, hu⟩ ↦ ⟨c * ru, by
      change f d * (f c * u) = f (c * ru)
      rw [mul_left_comm, hu, ← map_mul, mul_comm c ru]⟩) hy
  let x : t := ⟨z, hz⟩
  let d_other : R := ∏ j ∈ Finset.univ.erase x, d_x j
  have hsplit : d = d_other * d_x x := by
    dsimp only [d, d_other]
    rw [← Finset.mul_prod_erase Finset.univ d_x (Finset.mem_univ x), mul_comm]
  refine ⟨d_other * a_x x, ?_⟩
  rw [hsplit, map_mul, map_mul, mul_assoc, hd_eq x, ← map_mul]

private lemma isIso_comp' {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) := by
  rcases hf with ⟨⟨fi, hfl, hfr⟩⟩
  rcases hg with ⟨⟨gi, hgl, hgr⟩⟩
  refine ⟨⟨gi ≫ fi, ?_, ?_⟩⟩
  · calc (f ≫ g) ≫ (gi ≫ fi) = f ≫ (g ≫ gi) ≫ fi := by simp only [Category.assoc]
      _ = 𝟙 X := by rw [hgl, Category.id_comp, hfl]
  · calc (gi ≫ fi) ≫ (f ≫ g) = gi ≫ (fi ≫ f) ≫ g := by simp only [Category.assoc]
      _ = 𝟙 Z := by rw [hfr, Category.id_comp, hgr]

private lemma isIso_resLE_of_bijective_app {A B : Scheme.{0}} (p : A ⟶ B)
    {V : B.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen (p ⁻¹ᵁ V))
    (hbij : Function.Bijective (p.app V).hom) :
    IsIso (p.resLE V (p ⁻¹ᵁ V) le_rfl) := by
  let p_res := p.resLE V (p ⁻¹ᵁ V) le_rfl
  have : IsAffine V.toScheme := hV
  have : IsAffine (p ⁻¹ᵁ V).toScheme := hU
  have hcomm : p_res ≫ V.ι = (p ⁻¹ᵁ V).ι ≫ p := Scheme.Hom.resLE_comp_ι p le_rfl
  have happ := Scheme.Hom.congr_app hcomm V
  have hV_iso : IsIso (V.ι.app V) :=
    Scheme.Hom.isIso_app V.ι V (by simp)
  have hU_iso : IsIso ((p ⁻¹ᵁ V).ι.app (p ⁻¹ᵁ V)) :=
    Scheme.Hom.isIso_app (p ⁻¹ᵁ V).ι (p ⁻¹ᵁ V) (by simp)
  have hp_iso : IsIso (p.app V) := (ConcreteCategory.isIso_iff_bijective (p.app V)).mpr hbij
  have hres_iso : IsIso (p_res.app (V.ι ⁻¹ᵁ V)) := by
    rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at happ
    have hcomp_iso : IsIso (V.ι.app V ≫ p_res.app (V.ι ⁻¹ᵁ V)) := by
      rw [happ]
      exact isIso_comp' (isIso_comp' hp_iso hU_iso) (CategoryTheory.Functor.map_isIso _ _)
    have : IsIso (V.ι.app V ≫ p_res.app (V.ι ⁻¹ᵁ V)) := hcomp_iso
    have : IsIso (V.ι.app V) := hV_iso
    exact IsIso.of_isIso_comp_left (V.ι.app V) _
  have htop : V.ι ⁻¹ᵁ V = ⊤ := eq_top_iff.mpr fun x _ ↦ x.2
  have htop_iso : IsIso (p_res.app ⊤) := by
    have hnat : V.toScheme.presheaf.map (eqToHom htop).op ≫ p_res.app (V.ι ⁻¹ᵁ V) =
        p_res.app ⊤ ≫ (p ⁻¹ᵁ V).toScheme.presheaf.map
          (eqToHom (congrArg (p_res ⁻¹ᵁ ·) htop)).op :=
      p_res.toShHom.hom.c.naturality (eqToHom htop).op
    have heq : p_res.app ⊤ =
        (V.toScheme.presheaf.map (eqToHom htop).op ≫ p_res.app (V.ι ⁻¹ᵁ V)) ≫
          (p ⁻¹ᵁ V).toScheme.presheaf.map
            (eqToHom (congrArg (p_res ⁻¹ᵁ ·) htop).symm).op := by
      rw [hnat, Category.assoc, ← CategoryTheory.Functor.map_comp]
      change _ = p_res.app ⊤ ≫ (p ⁻¹ᵁ V).toScheme.presheaf.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [heq]
    exact isIso_comp' (isIso_comp' (CategoryTheory.Functor.map_isIso _ _) hres_iso)
      (CategoryTheory.Functor.map_isIso _ _)
  have hspec_eq : p_res =
      ((p ⁻¹ᵁ V).toScheme.toSpecΓ ≫ Spec.map p_res.appTop) ≫ inv V.toScheme.toSpecΓ := by
    rw [IsIso.eq_comp_inv]
    exact Scheme.toSpecΓ_naturality p_res
  change IsIso p_res
  rw [hspec_eq]
  have hspec_map : IsIso (Spec.map p_res.appTop) := by
    have : IsIso p_res.appTop := htop_iso
    exact CategoryTheory.Functor.map_isIso Scheme.Spec p_res.appTop.op
  exact isIso_comp' (isIso_comp' inferInstance hspec_map) inferInstance

lemma isIso_resLE_basicOpen_of_clear {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (p : A ⟶ B) [IsFinite p] {V : B.Opens} (hV : IsAffineOpen V)
    {d : Γ(B, V)} (hd : d ≠ 0) (hp_inj : Function.Injective (p.app V).hom)
    (hclear : ∀ y : Γ(A, p ⁻¹ᵁ V), ∃ r : Γ(B, V), (p.app V).hom d * y = (p.app V).hom r) :
    IsIso (p.resLE (B.basicOpen d) (p ⁻¹ᵁ (B.basicOpen d)) le_rfl) := by
  let V_d := B.basicOpen d
  let U_d := p ⁻¹ᵁ V_d
  have hV_d : IsAffineOpen V_d := hV.basicOpen d
  have hU_d : IsAffineOpen U_d := hV_d.preimage p
  let dA : Γ(A, p ⁻¹ᵁ V) := (p.app V).hom d
  have hdA : dA ≠ 0 := fun h0 ↦ hd (hp_inj (h0.trans (map_zero _).symm))
  have hU_pre : U_d = A.basicOpen dA := p.preimage_basicOpen d
  let eA_res : Γ(A, A.basicOpen dA) ≅ Γ(A, U_d) :=
    A.presheaf.mapIso (eqToIso hU_pre).op
  have h_ne_pV : Nonempty (p ⁻¹ᵁ V) := by
    by_contra hnot
    have hbot : p ⁻¹ᵁ V = ⊥ := by
      ext x; exact ⟨fun hx ↦ hnot ⟨⟨x, hx⟩⟩, False.elim⟩
    have : Subsingleton Γ(A, p ⁻¹ᵁ V) := by rw [hbot]; infer_instance
    exact hdA (Subsingleton.elim dA 0)
  have : AlgebraicGeometry.IsIntegral (p ⁻¹ᵁ V).toScheme :=
    isIntegral_of_isOpenImmersion (p ⁻¹ᵁ V).ι
  have : IsDomain Γ(A, p ⁻¹ᵁ V) :=
    (p ⁻¹ᵁ V).topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  let _ : Algebra Γ(B, V) Γ(B, V_d) :=
    (B.presheaf.map (homOfLE (B.basicOpen_le d)).op).hom.toAlgebra
  have hlocB : IsLocalization.Away d Γ(B, V_d) := hV.isLocalization_basicOpen d
  let _ : Algebra Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) :=
    (A.presheaf.map (homOfLE (A.basicOpen_le dA)).op).hom.toAlgebra
  have hlocA : IsLocalization.Away dA Γ(A, A.basicOpen dA) :=
    (hV.preimage p).isLocalization_basicOpen dA
  have hnat (x : Γ(B, V)) :
      (p.app V_d).hom (algebraMap Γ(B, V) Γ(B, V_d) x) =
        eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) ((p.app V).hom x)) := by
    have h1 := ConcreteCategory.congr_hom
      (p.toShHom.hom.c.naturality (homOfLE (B.basicOpen_le d)).op) x
    change (p.app V_d).hom ((B.presheaf.map (homOfLE (B.basicOpen_le d)).op).hom x) =
      (A.presheaf.map (homOfLE (p.preimage_mono (B.basicOpen_le d))).op).hom
        ((p.app V).hom x) at h1
    change (p.app V_d).hom ((B.presheaf.map (homOfLE (B.basicOpen_le d)).op).hom x) =
      (A.presheaf.map (homOfLE (A.basicOpen_le dA)).op ≫
        A.presheaf.map (eqToIso hU_pre).op.hom).hom ((p.app V).hom x)
    rw [← CategoryTheory.Functor.map_comp]
    refine h1.trans (congrArg (fun f ↦ (A.presheaf.map f).hom ((p.app V).hom x)) ?_)
    exact Subsingleton.elim _ _
  refine isIso_resLE_of_bijective_app p hV_d hU_d ⟨?_, ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (Submonoid.powers d) a
    obtain ⟨n, hn⟩ := s.2
    change d ^ n = (s : Γ(B, V)) at hn
    have hmul : a * (algebraMap Γ(B, V) Γ(B, V_d)) (d ^ n) =
        (algebraMap Γ(B, V) Γ(B, V_d)) m := by
      rw [hn]; exact hms
    have ha0 : (p.app V_d).hom a = 0 := ha
    have hm_map : (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA)) ((p.app V).hom m) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso eA_res.hom).1
      rw [← hnat m, ← hmul, map_mul, ha0, zero_mul]
      exact (map_zero _).symm
    have hm0 : m = 0 := by
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers dA)
        Γ(A, A.basicOpen dA) ((p.app V).hom m)).mp hm_map
      have hk' : dA ^ k * (p.app V).hom m = 0 := hk
      have hdk : dA ^ k ≠ 0 := pow_ne_zero _ hdA
      exact hp_inj (((mul_eq_zero.mp hk').resolve_left hdk).trans (map_zero _).symm)
    rw [hm0, map_zero] at hmul
    exact (IsLocalization.map_units Γ(B, V_d)
      (⟨d ^ n, n, rfl⟩ : Submonoid.powers d)).mul_right_inj.mp (by simpa [mul_comm] using hmul)
  · intro b
    let b' : Γ(A, A.basicOpen dA) := eA_res.inv.hom b
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (Submonoid.powers dA) b'
    obtain ⟨n, hn⟩ := s.2
    change dA ^ n = (s : Γ(A, p ⁻¹ᵁ V)) at hn
    obtain ⟨r, hr⟩ := hclear y
    let u_d : Γ(B, V_d)ˣ := (IsLocalization.map_units Γ(B, V_d)
      (⟨d ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers d)).unit
    refine ⟨(u_d⁻¹ : Γ(B, V_d)ˣ) * algebraMap Γ(B, V) Γ(B, V_d) r, ?_⟩
    have h1 : b' * algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) (dA ^ n) =
        algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) y := by
      rw [hn]; exact hys
    have he_cancel : eA_res.hom.hom b' = b := by
      change (eA_res.inv ≫ eA_res.hom).hom b = b
      rw [eA_res.inv_hom_id]; rfl
    have hb_eq : (p.app V_d).hom ((algebraMap Γ(B, V) Γ(B, V_d)) (d ^ (n + 1))) * b =
        (p.app V_d).hom ((algebraMap Γ(B, V) Γ(B, V_d)) r) := by
      rw [hnat, hnat]
      calc eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) ((p.app V).hom (d ^ (n + 1)))) * b
          = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) (dA ^ (n + 1))) *
              eA_res.hom.hom b' := by rw [he_cancel, map_pow]
        _ = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) (dA * dA ^ n)) *
              eA_res.hom.hom b' := by rw [pow_succ']
        _ = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) dA *
              algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) (dA ^ n)) *
              eA_res.hom.hom b' := by rw [map_mul]
        _ = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) dA) *
              eA_res.hom.hom (b' * algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) (dA ^ n)) := by
              rw [map_mul, map_mul]; ring
        _ = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) dA) *
              eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) y) := by rw [h1]
        _ = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) (dA * y)) := by
              rw [← map_mul, ← map_mul]
        _ = eA_res.hom.hom (algebraMap Γ(A, p ⁻¹ᵁ V) Γ(A, A.basicOpen dA) ((p.app V).hom r)) := by
              rw [hr]
    have hu_val : (u_d : Γ(B, V_d)) = algebraMap Γ(B, V) Γ(B, V_d) (d ^ (n + 1)) := rfl
    apply ((IsLocalization.map_units Γ(B, V_d)
      (⟨d ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers d)).map (p.app V_d).hom).mul_left_cancel
    calc (p.app V_d).hom (algebraMap Γ(B, V) Γ(B, V_d) (d ^ (n + 1))) *
          (p.app V_d).hom ((u_d⁻¹ : Γ(B, V_d)ˣ) * algebraMap Γ(B, V) Γ(B, V_d) r)
        = (p.app V_d).hom ((u_d : Γ(B, V_d)) *
            ((u_d⁻¹ : Γ(B, V_d)ˣ) * algebraMap Γ(B, V) Γ(B, V_d) r)) := by
            rw [← map_mul, hu_val]
      _ = (p.app V_d).hom (algebraMap Γ(B, V) Γ(B, V_d) r) := by
            rw [Units.mul_inv_cancel_left]
      _ = (p.app V_d).hom (algebraMap Γ(B, V) Γ(B, V_d) (d ^ (n + 1))) * b := hb_eq.symm

end IntegralityHelpers

section SetupIntegrality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma isIntegral_rmUab (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (U.G.X c).U_ab.toScheme := by
  let X := U.G.X c
  let C_aug := U.G.C_aug c
  have : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  have : Nonempty X.U_ab := ⟨(X.ηU X.τ₀) (IsLocalRing.closedPoint ℂ)⟩
  have : Nonempty (rmAugOpenAbelianLocus X C_aug) :=
    ⟨(rmAugOpenAbelianIso X C_aug).inv ((X.ηU X.τ₀) (IsLocalRing.closedPoint ℂ))⟩
  have : AlgebraicGeometry.IsIntegral (rmAugOpenAbelianLocus X C_aug).toScheme :=
    isIntegral_of_isOpenImmersion (rmAugOpenAbelianLocus X C_aug).ι
  have : IsOpenImmersion (rmAugOpenAbelianIso X C_aug).inv := IsOpenImmersion.of_isIso _
  exact isIntegral_of_isOpenImmersion (rmAugOpenAbelianIso X C_aug).inv

lemma isIntegral_augMinCompactOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    AlgebraicGeometry.IsIntegral (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have : AlgebraicGeometry.IsIntegral (rmMinCompactAug (U.G.X c) (U.G.C_aug c)) :=
    isIntegral_rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  let D := rmAugMinCompactData (U.G.X c) (U.G.C_aug c)
  have : AlgebraicGeometry.IsIntegral D.minCompact := D.isIntegral_minCompact
  have hne : Nonempty (augMinCompactOpen (U.G.X c) (U.G.C_aug c)) := by
    let X := U.G.X c
    let C_aug := U.G.C_aug c
    let g := (rmAugOpenAbelianIso X C_aug).inv (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ))
    have hg_mem : (rmAugProjNull C_aug).left g.1 ∈ rmAugCuspLocusCompl (U.G.C0_aug c) :=
      rmAugOpenAbelianLocus_le_preimage_cuspLocusCompl X C_aug g.2
    obtain ⟨y, hy⟩ := D.isDominant_toLo.denseRange.exists_mem_open
      (rmAugCuspLocusCompl (U.G.C0_aug c)).isOpen ⟨_, hg_mem⟩
    exact ⟨⟨y, hy⟩⟩
  exact isIntegral_of_isOpenImmersion (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι

end SetupIntegrality

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
