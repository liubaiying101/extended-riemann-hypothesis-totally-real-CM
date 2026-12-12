module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Tensor Cover & `q`-Expansion Algebra Homomorphisms on `Z0JoinGlob` (`GeneralCuspZ0QExpMaps`)

Constructs the surjective `U.G.OGlob`-algebra tensor cover `z0PiTens stp`, the `q`-expansion
algebra hom `z0PhiTens stp`, and the `U_K1`-denominator-clearing lemma `k1_clear_denom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExpMaps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma appLE_eq_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens}
    {V : X.Opens} (hV : V ≤ f ⁻¹ᵁ U) (hV' : V ≤ g ⁻¹ᵁ U) (a : Γ(Y, U)) :
    f.appLE U V hV a = g.appLE U V hV' a := by
  cases h; rfl

lemma appLE_openBaseRingHom {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (sX : X ⟶ Spec (.of R)) (sY : Y ⟶ Spec (.of R)) (hf : f ≫ sY = sX)
    {U : Y.Opens} {V : X.Opens} (hUV : V ≤ f ⁻¹ᵁ U) (o : R) :
    f.appLE U V hUV (openBaseRingHom sY U o) = openBaseRingHom sX V o := by
  dsimp only [openBaseRingHom]
  change (sY.appLE ⊤ U (fun _ _ ↦ trivial) ≫ f.appLE U V hUV).hom ((Scheme.ΓSpecIso (.of R)).inv o) =
    (sX.appLE ⊤ V (fun _ _ ↦ trivial)).hom ((Scheme.ΓSpecIso (.of R)).inv o)
  have hcomp : sY.appLE ⊤ U (fun _ _ ↦ trivial) ≫ f.appLE U V hUV =
      sX.appLE ⊤ V (fun _ _ ↦ trivial) := by
    cases hf; erw [Scheme.Hom.appLE_comp_appLE]
  rw [hcomp]

lemma mapFormalQSeries_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : FormalQSeries F M₁ R) :
    TateCuspData.mapFormalQSeries φ (formalQSeriesOfLe hM R f) =
      formalQSeriesOfLe hM S (TateCuspData.mapFormalQSeries φ f) := by
  apply FormalQSeries.ext; funext ν
  change φ (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then φ (f.coeff ⟨ν.1, h, ν.2.2⟩) else 0
  by_cases h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

lemma germToFunctionField_presheaf_map {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {U V : X.Opens} (hUV : U ≤ V) [Nonempty U] [Nonempty V] (s : Γ(X, V)) :
    (X.germToFunctionField U).hom (X.presheaf.map (homOfLE hUV).op s) =
      (X.germToFunctionField V).hom s :=
  ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE hUV) (genericPoint X) _) s

lemma germToFunctionField_openBaseRingHom {O : Type} [CommRing O] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of O)) (U : X.Opens) [Nonempty U] (o : O) :
    (X.germToFunctionField U).hom (openBaseRingHom sX U o) = toStalkO sX (genericPoint X) o := by
  change ((Scheme.ΓSpecIso (.of O)).inv ≫ sX.app ⊤ ≫
      X.presheaf.map (homOfLE (by intro _ _; trivial : U ≤ sX ⁻¹ᵁ ⊤)).op ≫
      X.presheaf.germ U (genericPoint X) _).hom o =
    ((Scheme.ΓSpecIso (.of O)).inv ≫ sX.app ⊤ ≫
      X.presheaf.germ (sX ⁻¹ᵁ ⊤) (genericPoint X) trivial).hom o
  rw [TopCat.Presheaf.germ_res]

lemma oGlobToBigCyc_inj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hD : orbitMBig M 𝔫 ∣ D) :
    Function.Injective (oGlobToBigCyc M 𝔫 D hD) :=
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  (kGlobToBigCyc M 𝔫 D hD).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)

lemma exists_list_tmul {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] (u : A ⊗[R] B) :
    ∃ l : List (A × B), u = (l.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => exact ⟨[(a, b)], by simp⟩
  | add x y hx hy =>
    obtain ⟨l₁, rfl⟩ := hx; obtain ⟨l₂, rfl⟩ := hy
    exact ⟨l₁ ++ l₂, by simp [List.sum_append]⟩

/-- Surjective `U.G.OGlob`-algebra tensor map onto `Γ(Z0, stp.W₀)`. -/
def z0PiTens {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q; let g_q := ch.g_q
    letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
    letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
    letI := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom stp.W₀
    Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) ⊗[M.OGlob] Γ((M.C0_aug c_q).scheme.left, stp.V₂) →ₐ[M.OGlob]
      Γ((Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left, stp.W₀) :=
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q; let g_q := ch.g_q
  letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  letI := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom stp.W₀
  let f₁ : Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) →ₐ[M.OGlob]
      Γ((Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left, stp.W₀) :=
    { toRingHom := ((joinToBase M 𝔫 c₀ c_q g_q).left.appLE stp.V₁ stp.W₀ stp.hW₀_le₁).hom
      commutes' := fun o ↦
        appLE_openBaseRingHom (joinToBase M 𝔫 c₀ c_q g_q).left _ _
          (Over.w (joinToBase M 𝔫 c₀ c_q g_q)) stp.hW₀_le₁ o }
  let f₂ : Γ((M.C0_aug c_q).scheme.left, stp.V₂) →ₐ[M.OGlob]
      Γ((Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left, stp.W₀) :=
    { toRingHom := ((joinToC0 M 𝔫 c₀ c_q g_q).left.appLE stp.V₂ stp.W₀ stp.hW₀_le₂).hom
      commutes' := fun o ↦
        appLE_openBaseRingHom (joinToC0 M 𝔫 c₀ c_q g_q).left _ _
          (Over.w (joinToC0 M 𝔫 c₀ c_q g_q)) stp.hW₀_le₂ o }
  Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _

lemma surjective_z0PiTens {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    Function.Surjective (z0PiTens stp) := by
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q; let g_q := ch.g_q
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  let _ := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom stp.W₀
  let U_fac : ∀ b : Bool, (z0BoolTarget M 𝔫 c₀ c_q b).left.Opens
    | false => stp.V₁ | true => stp.V₂
  let hU_fac : ∀ b, IsAffineOpen (U_fac b) := fun b ↦ match b with
    | false => stp.hV₁_aff | true => stp.hV₂_aff
  obtain ⟨hV_pb, hgen⟩ := isAffineOpen_pi_inf_opens (z0BoolTarget M 𝔫 c₀ c_q) U_fac hU_fac
  let V_pb := Finset.univ.inf fun b : Bool ↦ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) b).left ⁻¹ᵁ U_fac b
  have hW₀_eq : (joinToBool M 𝔫 c₀ c_q g_q).left ⁻¹ᵁ V_pb = stp.W₀ := stp.hW₀_eq.symm
  have _ : IsClosedImmersion (joinToBool M 𝔫 c₀ c_q g_q).left :=
    isClosedImmersion_joinToBool M 𝔫 c₀ c_q g_q
  let _ : Algebra M.OGlob Γ((∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q)).left, V_pb) :=
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q)).hom.appLE ⊤ V_pb
      (fun _ _ ↦ trivial)).hom.toAlgebra
  intro s
  obtain ⟨s₀, hs₀⟩ := (joinToBool M 𝔫 c₀ c_q g_q).left.app_surjective V_pb hV_pb
    (((Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left.presheaf.map (homOfLE hW₀_eq.le).op) s)
  have hs_le : ((joinToBool M 𝔫 c₀ c_q g_q).left.appLE V_pb stp.W₀ hW₀_eq.ge) s₀ = s := by
    change ((joinToBool M 𝔫 c₀ c_q g_q).left.app V_pb ≫
      (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left.presheaf.map (homOfLE hW₀_eq.ge).op) s₀ = s
    let X := (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left
    let W₀ : X.Opens := stp.W₀
    have hmap : ∀ (f : W₀ ⟶ W₀) (x : Γ(X, W₀)), X.presheaf.map f.op x = x := fun f x ↦ by
      rw [Subsingleton.elim f (𝟙 W₀), CategoryTheory.op_id, CategoryTheory.Functor.map_id,
        ConcreteCategory.id_apply]
    rw [ConcreteCategory.comp_apply, hs₀, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, homOfLE_comp]
    exact hmap _ s
  have hadj : ∀ t : Γ((∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q)).left, V_pb),
      ∃ u, z0PiTens stp u = (joinToBool M 𝔫 c₀ c_q g_q).left.appLE V_pb stp.W₀ hW₀_eq.ge t := by
    intro t
    have hsub : t ∈ Algebra.adjoin M.OGlob (⋃ j : Bool, Set.range fun a : Γ((z0BoolTarget M 𝔫 c₀ c_q j).left, U_fac j) ↦
        ((Pi.π (z0BoolTarget M 𝔫 c₀ c_q) j).left.appLE (U_fac j) V_pb
          (Finset.inf_le (f := fun k : Bool ↦ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) k).left ⁻¹ᵁ U_fac k)
            (Finset.mem_univ j))) a) := by rw [hgen]; trivial
    induction hsub using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_iUnion] at hx
      obtain ⟨b, a, rfl⟩ := hx
      rcases b with _ | _
      · refine ⟨a ⊗ₜ 1, ?_⟩
        dsimp only [z0PiTens]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change ((joinToBase M 𝔫 c₀ c_q g_q).left.appLE stp.V₁ stp.W₀ stp.hW₀_le₁) a =
          ((Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false).left.appLE stp.V₁ V_pb _ ≫
            (joinToBool M 𝔫 c₀ c_q g_q).left.appLE V_pb stp.W₀ hW₀_eq.ge) a
        rw [Scheme.Hom.appLE_comp_appLE]
        refine appLE_eq_of_eq ?_ _ _ a
        change (joinToBase M 𝔫 c₀ c_q g_q).left =
          (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false).left
        dsimp only [joinToBool]; erw [limit.lift_π]; rfl
      · refine ⟨1 ⊗ₜ a, ?_⟩
        dsimp only [z0PiTens]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change ((joinToC0 M 𝔫 c₀ c_q g_q).left.appLE stp.V₂ stp.W₀ stp.hW₀_le₂) a =
          ((Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true).left.appLE stp.V₂ V_pb _ ≫
            (joinToBool M 𝔫 c₀ c_q g_q).left.appLE V_pb stp.W₀ hW₀_eq.ge) a
        rw [Scheme.Hom.appLE_comp_appLE]
        refine appLE_eq_of_eq ?_ _ _ a
        change (joinToC0 M 𝔫 c₀ c_q g_q).left =
          (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true).left
        dsimp only [joinToBool]; erw [limit.lift_π]; rfl
    | algebraMap o =>
      refine ⟨algebraMap M.OGlob _ o, ?_⟩
      rw [AlgHom.commutes]
      exact (appLE_openBaseRingHom (joinToBool M 𝔫 c₀ c_q g_q).left _ _
        (Over.w (joinToBool M 𝔫 c₀ c_q g_q)) hW₀_eq.ge o).symm
    | add x y _ _ ihx ihy =>
      obtain ⟨ux, hux⟩ := ihx; obtain ⟨uy, huy⟩ := ihy
      exact ⟨ux + uy, by rw [map_add, map_add, hux, huy]⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨ux, hux⟩ := ihx; obtain ⟨uy, huy⟩ := ihy
      exact ⟨ux * uy, by rw [map_mul, map_mul, hux, huy]⟩
  obtain ⟨u, hu⟩ := hadj s₀
  exact ⟨u, hu.trans hs_le⟩

/-- Left `q`-expansion algebra hom from `Γ(orbitBaseScheme, stp.V₁)`. -/
def z0Phi₁ {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    let M := U.G; let c₀ := ch.c₀
    letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
    Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) →ₐ[M.OGlob] FractionRing (FormalQSeries F (z0AmbLat ch) M.OGlob) :=
  let M := U.G; let c₀ := ch.c₀
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F ch.cp_q.M_big M.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ch.cp_q.M_big M.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : Nonempty stp.V₁ := ⟨⟨genericPoint _, stp.hgenV₁⟩⟩
  let hlat : (ch.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ z0AmbLat ch :=
    left_le_fracIdealSup _ _
  { toRingHom := (formalQSeriesFracOfLe hlat M.OGlob).comp
      (ch.td_q.qExpO.comp ((kZToTwistedField M 𝔫 c₀).comp
        ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom))
    commutes' := fun o ↦ by
      have h1 : ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom
            (openBaseRingHom (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁ o) =
          orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o) := by
        rw [germToFunctionField_openBaseRingHom (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁ o,
          orbitBaseConstHom, schemeConstFieldHom_algebraMap]; rfl
      change formalQSeriesFracOfLe hlat M.OGlob (ch.td_q.qExpO (kZToTwistedField M 𝔫 c₀
          (((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom
            (openBaseRingHom (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁ o)))) =
        algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _ (FormalQSeries.constHom o)
      rw [h1]
      change formalQSeriesFracOfLe hlat M.OGlob
          (ch.td_q.qExpO (kGlobToTwistedField M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o))) = _
      have hq : ch.td_q.qExpO (kGlobToTwistedField M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o)) =
          algebraMap (FormalQSeries F ch.cp_q.M_big M.OGlob) _ (FormalQSeries.constHom o) := by
        apply (mapFracFormalQSeriesRing ch.cp_q.M_big (IsFractionRing.injective M.OGlob M.KGlob)).injective
        rw [ch.td_q.hqExpO_toK, ch.td_q.hqExpK_const, mapFracFormalQSeriesRing_algebraMap]
        congr 1; apply FormalQSeries.ext; funext ν
        change (if ν = PosSupport.zero ch.cp_q.M_big then algebraMap M.OGlob M.KGlob o else 0) =
          algebraMap M.OGlob M.KGlob (if ν = PosSupport.zero ch.cp_q.M_big then o else 0)
        split_ifs <;> simp
      rw [hq, formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_constHom] }

/-- Right `q`-expansion algebra hom from `Γ((M.C0_aug c_q).scheme.left, stp.V₂)`. -/
def z0Phi₂ {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    let M := U.G; let c_q := ch.c_q
    letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
    Γ((M.C0_aug c_q).scheme.left, stp.V₂) →ₐ[M.OGlob] FractionRing (FormalQSeries F (z0AmbLat ch) M.OGlob) :=
  let M := U.G; let c_q := ch.c_q
  let _ := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  let resV₂ : Γ((M.C0_aug c_q).scheme.left, stp.V₂) →+*
      Γ((M.C0_aug c_q).scheme.left, (rmAugC0Bundle (M.C0_aug c_q)).opens (Sum.inl 0)) :=
    ((M.C0_aug c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom
  let hlat : (rmAugQLattice (P.t c_q) (M.he c_q) odd_one (M.hr c_q) : FractionalIdeal (𝓞 F)⁰ F) ≤
      z0AmbLat ch := right_le_fracIdealSup _ _
  { toRingHom := (algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _).comp
      ((formalQSeriesOfLe hlat M.OGlob).comp
        ((FormalRingQ0 _ _ _ M.OGlob).subtype.comp
          ((rmAugNullChartToFormalRingQ0 M.hιO stp.ζ_T stp.hζ_T (M.C0_aug c_q)).comp resV₂)))
    commutes' := fun o ↦ by
      have hres : resV₂ (openBaseRingHom (M.C0_aug c_q).scheme.hom stp.V₂ o) =
          openBaseRingHom (M.C0_aug c_q).scheme.hom ((rmAugC0Bundle (M.C0_aug c_q)).opens (Sum.inl 0)) o :=
        appLE_openBaseRingHom (𝟙 (M.C0_aug c_q).scheme.left) (M.C0_aug c_q).scheme.hom
          (M.C0_aug c_q).scheme.hom (Category.id_comp _) stp.hV₂_eq.ge o
      change (algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _)
          (formalQSeriesOfLe hlat M.OGlob (rmAugNullChartToFormalRingQ0 M.hιO stp.ζ_T stp.hζ_T
            (M.C0_aug c_q) (resV₂ (openBaseRingHom (M.C0_aug c_q).scheme.hom stp.V₂ o))).1) =
        algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _ (FormalQSeries.constHom o)
      rw [hres, rmAugNullChartToFormalRingQ0_openBaseRingHom M.hιO stp.ζ_T stp.hζ_T (M.C0_aug c_q) o]
      change algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _
          (formalQSeriesOfLe hlat M.OGlob (FormalQSeries.constHom o)) = _
      rw [formalQSeriesOfLe_constHom] }

/-- Tensor-product `q`-expansion algebra hom matching `z0PiTens stp`. -/
def z0PhiTens {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
    letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
    letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
    Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) ⊗[M.OGlob] Γ((M.C0_aug c_q).scheme.left, stp.V₂) →ₐ[M.OGlob]
      FractionRing (FormalQSeries F (z0AmbLat ch) M.OGlob) :=
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
  letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  Algebra.TensorProduct.lift (z0Phi₁ stp) (z0Phi₂ stp) fun _ _ ↦ Commute.all _ _

lemma k1_clear_denom {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) (a : Γ(orbitBaseScheme U.G 𝔫 ch.c₀, stp.V₁)) :
    let M := U.G; let c₀ := ch.c₀; let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
    letI : Nonempty stp.V₁ := ⟨⟨genericPoint _, stp.hgenV₁⟩⟩
    letI : Nonempty ch.td_q.qd.ch.W_K1 :=
      ⟨⟨genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)), stp.hW_K1'_le_W stp.hgen_K1'⟩⟩
    ∃ (k : ℕ) (n : Γ(U_K1, ch.td_q.qd.ch.W_K1)),
      (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
          ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁ a) *
        ((U_K1.germToFunctionField ch.td_q.qd.ch.W_K1).hom stp.r_K1) ^ k =
        (U_K1.germToFunctionField ch.td_q.qd.ch.W_K1).hom n ∧
      ∀ τ : HilbertHalfSpace F,
        LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left (U_K1.basicOpen stp.r_K1) →
        ofSection a (.of ℂ) ((orbitBaseClosure M 𝔫 c₀).point (ch.g_q • τ)).left *
          (ofSection stp.r_K1 (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left) ^ k =
          ofSection n (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left := by
  let M := U.G; let c₀ := ch.c₀; let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have _ : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  have _ : Nonempty stp.V₁ := ⟨⟨genericPoint _, stp.hgenV₁⟩⟩
  have _ : Nonempty ch.td_q.qd.ch.W_K1 :=
    ⟨⟨genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)), stp.hW_K1'_le_W stp.hgen_K1'⟩⟩
  have _ : Nonempty (U_K1.basicOpen stp.r_K1) := ⟨⟨genericPoint U_K1, stp.hgen_K1'⟩⟩
  have := ch.td_q.qd.ch.hW_K1_aff.isLocalization_basicOpen stp.r_K1
  let a' := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left.appLE stp.V₁ (U_K1.basicOpen stp.r_K1)
    stp.hW_K1'_le_V₁ a
  obtain ⟨k, n, hnk⟩ := IsLocalization.Away.surj stp.r_K1 a'
  refine ⟨k, n, ?_, ?_⟩
  · have hnk' : a' * (U_K1.presheaf.map (homOfLE (U_K1.basicOpen_le stp.r_K1)).op stp.r_K1) ^ k =
        U_K1.presheaf.map (homOfLE (U_K1.basicOpen_le stp.r_K1)).op n := hnk
    have hgerm := congrArg (U_K1.germToFunctionField (U_K1.basicOpen stp.r_K1)).hom hnk'
    rw [map_mul, map_pow, germToFunctionField_presheaf_map, germToFunctionField_presheaf_map] at hgerm
    have hpull : (U_K1.germToFunctionField (U_K1.basicOpen stp.r_K1)).hom a' =
        (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
          ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁ a) := by
      change (U_K1.germToFunctionField (U_K1.basicOpen stp.r_K1)).hom
          ((U_K1.presheaf.map (homOfLE stp.hW_K1'_le_V₁).op).hom
            ((orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left.app stp.V₁ a)) = _
      rw [germToFunctionField_presheaf_map]
      exact (ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left stp.V₁) a).symm
    rwa [hpull] at hgerm
  · intro τ hτ
    let pt := ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left
    have hτW : LandsIn pt ch.td_q.qd.ch.W_K1 := fun _ ht ↦ stp.hW_K1'_le_W (hτ ht)
    have hev := congrArg (fun s ↦ ofSection s (.of ℂ) pt) hnk
    change ofSection (a' * (U_K1.presheaf.map (homOfLE (U_K1.basicOpen_le stp.r_K1)).op) stp.r_K1 ^ k)
        (.of ℂ) pt = ofSection (U_K1.presheaf.map (homOfLE (U_K1.basicOpen_le stp.r_K1)).op n) (.of ℂ) pt at hev
    rw [ofSection_eq hτ, ofSection_eq hτ, map_mul, map_pow, ← ofSection_eq hτ, ← ofSection_eq hτ,
      ← ofSection_eq hτ] at hev
    have hr_res : ofSection (U_K1.presheaf.map (homOfLE (U_K1.basicOpen_le stp.r_K1)).op stp.r_K1)
        (.of ℂ) pt = ofSection stp.r_K1 (.of ℂ) pt := by
      change ofSection (Scheme.Hom.appLE (𝟙 U_K1) _ _ (U_K1.basicOpen_le stp.r_K1) stp.r_K1) (.of ℂ) pt = _
      erw [ofSection_appLE (𝟙 U_K1) _ stp.r_K1 hτ]; rw [Category.comp_id]
    have hn_res : ofSection (U_K1.presheaf.map (homOfLE (U_K1.basicOpen_le stp.r_K1)).op n)
        (.of ℂ) pt = ofSection n (.of ℂ) pt := by
      change ofSection (Scheme.Hom.appLE (𝟙 U_K1) _ _ (U_K1.basicOpen_le stp.r_K1) n) (.of ℂ) pt = _
      erw [ofSection_appLE (𝟙 U_K1) _ n hτ]; rw [Category.comp_id]
    have ha_res : ofSection a' (.of ℂ) pt =
        ofSection a (.of ℂ) ((orbitBaseClosure M 𝔫 c₀).point (ch.g_q • τ)).left := by
      dsimp only [a']
      rw [ofSection_appLE (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left stp.hW_K1'_le_V₁ a hτ,
        ← Over.comp_left, orbitK1ToBase_point]
    rwa [hr_res, hn_res, ha_res] at hev

end Z0QExpMaps

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
