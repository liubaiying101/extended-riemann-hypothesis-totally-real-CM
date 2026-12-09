module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowRootDescent
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Cross-Relation `hrel` for Projective-Chart Minors (`MinorRel`)

Proves `exists_minor_cross_rel_of_compat` (`h_T k • s_j = h_T j • s_k`) on `U_formal` by:
1. Finding a basic open `U₀ = X.U_ab.basicOpen a₀ ≤ nonvanishingLocus (localMinor i₂) ⊓ ctx.V'`
   containing `ι_f(η_{(ϖ)})`, and clearing denominators via `ctx.hV.isLocalization_basicOpen a₀`.
2. Comparing `U_formal`-pullback (via `eq_zero_of_res_eq_zero` on `ι_f ⁻¹ᵁ U₀`) and
   `atImInfty` evaluation (multiplying by `qExp a` to cover any `qExp a = 0` locus and applying
   `formalQSeries_eq_zero_of_eventually_atImInfty` + `isDomain`).
3. Cancelling `(puncturedFun (qExp a))^(p_j + p_k) * puncturedFun (h_T i₂) ≠ 0` via
   `PowRootDescent.eq_of_smul_eq_of_ne_zero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section MinorRelHelpers

private lemma appLE_res {X Y : Scheme.{0}} (f : Y ⟶ X) {V' V : X.Opens} (hV'V : V' ≤ V)
    {W : Y.Opens} (hW : W ≤ f ⁻¹ᵁ V') (a₀ : Γ(X, V)) :
    (f.appLE V' W hW).hom (X.presheaf.map (homOfLE hV'V).op a₀) =
      (f.appLE V W (hW.trans (f.preimage_mono hV'V))).hom a₀ := by
  dsimp only [Scheme.Hom.appLE]
  have hnat := ConcreteCategory.congr_hom (f.toShHom.hom.c.naturality (homOfLE hV'V).op) a₀
  change (f.app V').hom (X.presheaf.map (homOfLE hV'V).op a₀) =
    (Y.presheaf.map (homOfLE (f.preimage_mono hV'V)).op).hom ((f.app V).hom a₀) at hnat
  rw [ConcreteCategory.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply, hnat,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma mem_basicOpen_of_ofSection_ne_zero {S : Scheme.{0}} {V : S.Opens}
    (q : Spec (.of ℂ) ⟶ S) (hqV : New.LandsIn q V) {a : Γ(S, V)}
    (ha : ofSection a (.of ℂ) q ≠ 0) :
    New.LandsIn q (S.basicOpen a) := by
  have hle : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V := ((landsIn_iff_preimage_eq_top q V).mp hqV).ge
  let c : Γ(Spec (.of ℂ), ⊤) := (q.appLE V ⊤ hle).hom a
  have hc_unit : IsUnit c := by
    have hval : ofSection a (.of ℂ) q = (Scheme.ΓSpecIso (.of ℂ)).hom.hom c := by
      rw [ofSection_eq hqV a]; rfl
    have hc0 : (Scheme.ΓSpecIso (.of ℂ)).hom.hom c ≠ 0 := hval ▸ ha
    have hinv : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom c)) :=
      (Ne.isUnit hc0).map _
    simpa [← ConcreteCategory.comp_apply, ← RingHom.comp_apply] using hinv
  have htop : (Spec (.of ℂ)).basicOpen c = ⊤ := (Spec (.of ℂ)).basicOpen_of_isUnit hc_unit
  have htop' : (Spec (.of ℂ)).basicOpen ((q.app V).hom a) = ⊤ := by
    have hres_top : (Spec (.of ℂ)).basicOpen c ≤ (Spec (.of ℂ)).basicOpen ((q.app V).hom a) := by
      change (Spec (.of ℂ)).basicOpen
        ((Spec (.of ℂ)).presheaf.map (homOfLE hle).op ((q.app V).hom a)) ≤ _
      rw [(Spec (.of ℂ)).basicOpen_res ((q.app V).hom a) (homOfLE hle).op]
      exact inf_le_right
    exact top_le_iff.mp (htop ▸ hres_top)
  intro pt _
  change pt ∈ q ⁻¹ᵁ S.basicOpen a
  rw [q.preimage_basicOpen a, htop']
  trivial

private lemma eq_zero_of_res_eq_zero {Y : Scheme.{0}} [IsIntegral Y]
    (L : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L]
    {W₀ : Y.Opens} (hW₀ : (W₀ : Set Y).Nonempty) {s : Γ(L, ⊤)}
    (hs : L.presheaf.map W₀.leTop.op s = 0) :
    s = 0 := by
  refine TopCat.Presheaf.section_ext (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    ⊤ s 0 fun x _ ↦ ?_
  rw [map_zero]
  obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L x
  let b : Γ(L, V) := Scheme.Modules.trivializationGenerator L tr
  have hb : L.nonvanishingLocus b = V :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator tr
  obtain ⟨c, hc⟩ :=
    Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hb.ge (L.presheaf.map V.leTop.op s)
  change c • b = L.presheaf.map V.leTop.op s at hc
  obtain ⟨y, _, hyV, hyW₀⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) (V : Set Y) W₀
    V.isOpen W₀.isOpen ⟨x, Set.mem_univ _, hxV⟩ ⟨hW₀.some, Set.mem_univ _, hW₀.some_mem⟩
  let W₁ : Y.Opens := V ⊓ W₀
  have hcb : Y.presheaf.map (homOfLE (inf_le_left : W₁ ≤ V)).op c •
      L.presheaf.map (homOfLE (inf_le_left : W₁ ≤ V)).op b = 0 := by
    rw [← Scheme.Modules.map_smul, hc, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have heq : (homOfLE (inf_le_left : W₁ ≤ V) ≫ V.leTop : W₁ ⟶ ⊤) =
        homOfLE (inf_le_right : W₁ ≤ W₀) ≫ W₀.leTop := rfl
    rw [← op_comp, heq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hs, map_zero]
  have hc_res : Y.presheaf.map (homOfLE (inf_le_left : W₁ ≤ V)).op c = 0 :=
    ((Scheme.Modules.le_nonvanishingLocus_iff b (𝟙 V)).mp (by rw [hb]) W₁
      (homOfLE inf_le_left)).injective (by
        rw [Category.comp_id, zero_smul]; exact hcb)
  have hc_germ : Y.presheaf.germ V y hyV c = 0 := by
    rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_left : W₁ ≤ V)) y ⟨hyV, hyW₀⟩ c,
      hc_res, map_zero]
  have hc0 : c = 0 := germ_injective_of_isIntegral Y y hyV
    (hc_germ.trans (map_zero (Y.presheaf.germ V y hyV).hom).symm)
  have hsV : L.presheaf.map V.leTop.op s = 0 := by rw [← hc, hc0, zero_smul]
  rw [← TopCat.Presheaf.germ_res_apply L.presheaf V.leTop x hxV s, hsV, map_zero]

private lemma isLocalization_clear_denom {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (a₀ : R) (hloc : IsLocalization.Away a₀ S) (c : S) :
    ∃ (b₀ : R) (p : ℕ), algebraMap R S (a₀ ^ p) * c = algebraMap R S b₀ := by
  obtain ⟨⟨b₀, s⟩, hbp⟩ := IsLocalization.surj (Submonoid.powers a₀) c
  obtain ⟨p, hp⟩ := s.2
  change a₀ ^ p = ↑s at hp
  exact ⟨b₀, p, by rw [mul_comm, hp]; exact hbp⟩

private lemma ofSection_res_eq {S : Scheme.{0}} {V' V : S.Opens} (hV'V : V' ≤ V)
    (q : Spec (.of ℂ) ⟶ S) (hqV' : New.LandsIn q V') (a₀ : Γ(S, V)) :
    ofSection (S.presheaf.map (homOfLE hV'V).op a₀) (.of ℂ) q = ofSection a₀ (.of ℂ) q := by
  have hqV : New.LandsIn q V := fun x hx ↦ hV'V (hqV' hx)
  rw [ofSection_eq hqV', ofSection_eq hqV]
  change (Scheme.ΓSpecIso (.of ℂ)).hom.hom
      ((q.appLE V' ⊤ ((landsIn_iff_preimage_eq_top q V').mp hqV').ge).hom
        (S.presheaf.map (homOfLE hV'V).op a₀)) =
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom
      ((q.appLE V ⊤ ((landsIn_iff_preimage_eq_top q V).mp hqV).ge).hom a₀)
  rw [appLE_res]

end MinorRelHelpers

section MinorRelMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- **Cross-relation `hrel` for projective-chart minors (`h_T k • s_j = h_T j • s_k`)**. -/
theorem exists_minor_cross_rel_of_compat
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (compat : RMChartQExpCompat X ctx)
    (i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (hgen₂ : (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ,
        specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus (ctx.globalMinor i₂))
    (hi₂ : puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₂) ≠ 0) :
    ∀ j k, puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T k) • ctx.globalMinor j =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) • ctx.globalMinor k := by
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  let U_f := (formalPunctured T I).toScheme
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  let _ : IsIntegrallyClosed T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  let _ : IsIntegral U_f := isIntegral_formalPunctured T I _ h_mem
  let _ : IsNormalScheme U_f := isNormalScheme_formalPunctured T I
  let η : U_f := ⟨_, h_mem⟩
  let L_X := (rmHodgeLine X).obj
  let L_f := ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj
  have hV'_le_V : ctx.V' ≤ ctx.V := fun _ ⟨w, _, hw⟩ ↦ by
    change _ ∈ ctx.V; rw [← hw, ← SetLike.mem_coe, ← ctx.hV.range_fromSpec]; exact ⟨w, rfl⟩
  have hη_loc₂ : ι_f η ∈ L_X.nonvanishingLocus (ctx.localMinor i₂) := by
    have h1 := hgen₂
    dsimp only [RMChartMinorCtx.globalMinor] at h1
    rw [pullbackSectionTop_eq] at h1
    change η ∈ ((Scheme.Modules.pullback ι_f).obj L_X).nonvanishingLocus _ at h1
    rw [ι_f.nonvanishingLocus_pullbackSectionsLE ctx.htop_V' (ctx.localMinor i₂)] at h1
    exact h1.2
  have hη_V : ι_f η ∈ ctx.V := ctx.hι_V (Set.mem_univ η)
  have hη_V' : ι_f η ∈ ctx.V' := ctx.hι_V' (Set.mem_univ η)
  obtain ⟨a₀, ha₀_le, hη_a₀⟩ := ctx.hV.exists_basicOpen_le
    (V := L_X.nonvanishingLocus (ctx.localMinor i₂) ⊓ ctx.V')
    ⟨ι_f η, ⟨hη_loc₂, hη_V'⟩⟩ hη_V
  let U₀ : X.U_ab.toScheme.Opens := X.U_ab.toScheme.basicOpen a₀
  have hU₀_nv : U₀ ≤ L_X.nonvanishingLocus (ctx.localMinor i₂) := ha₀_le.trans inf_le_left
  have hU₀_V' : U₀ ≤ ctx.V' := ha₀_le.trans inf_le_right
  have hU₀_V : U₀ ≤ ctx.V := X.U_ab.toScheme.basicOpen_le a₀
  let a : Γ(X.U_ab.toScheme, ctx.V') := X.U_ab.toScheme.presheaf.map (homOfLE hV'_le_V).op a₀
  have ha_ne_T : compat.qExp a ≠ 0 := by
    intro h0
    have hpre_U₀ : η ∈ U_f.basicOpen ((ι_f.app ctx.V).hom a₀) := by
      rw [← ι_f.preimage_basicOpen a₀]; exact hη_a₀
    have hu_germ := (U_f.mem_basicOpen ((ι_f.app ctx.V).hom a₀) η
      (ι_f.preimage_mono hU₀_V hη_a₀)).mp hpre_U₀
    have hzero : (ι_f.appLE ctx.V ⊤ (ctx.htop_V'.trans (ι_f.preimage_mono hV'_le_V))).hom a₀ = 0 := by
      rw [← appLE_res ι_f hV'_le_V ctx.htop_V' a₀]
      change (ι_f.appLE ctx.V' ⊤ ctx.htop_V').hom a = 0
      rw [compat.hq_pull a, h0]
      change ((formalPunctured T I).ι.appTop).hom ((Scheme.ΓSpecIso (.of T)).inv.hom 0) = 0
      rw [map_zero, map_zero]
    have hres : U_f.presheaf.germ ⊤ η trivial
        ((ι_f.appLE ctx.V ⊤ (ctx.htop_V'.trans (ι_f.preimage_mono hV'_le_V))).hom a₀) =
        U_f.presheaf.germ (ι_f ⁻¹ᵁ ctx.V) η (ι_f.preimage_mono hU₀_V hη_a₀)
          ((ι_f.app ctx.V).hom a₀) :=
      TopCat.Presheaf.germ_res_apply U_f.presheaf _ η _ _
    rw [← hres, congrArg (U_f.presheaf.germ ⊤ η trivial) hzero, map_zero] at hu_germ
    exact not_isUnit_zero hu_germ
  have hqa_ne_Uf : puncturedFun T I (compat.qExp a) ≠ 0 :=
    puncturedFun_ne_zero _ h_mem ha_ne_T
  have h_minor_rel (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      ∃ (b_m : Γ(X.U_ab.toScheme, ctx.V')) (p_m : ℕ),
        puncturedFun T I (compat.qExp a) ^ p_m • ctx.globalMinor m =
          puncturedFun T I (compat.qExp b_m) • ctx.globalMinor i₂ ∧
        compat.qExp a ^ p_m * compat.h_T m = compat.qExp b_m * compat.h_T i₂ := by
    let s₂_U₀ := L_X.presheaf.map (homOfLE hU₀_V').op (ctx.localMinor i₂)
    let s_U₀ := L_X.presheaf.map (homOfLE hU₀_V').op (ctx.localMinor m)
    have hU₀_nv' : U₀ ≤ L_X.nonvanishingLocus s₂_U₀ := by
      rw [Scheme.Modules.nonvanishingLocus_map (homOfLE hU₀_V')]
      exact le_inf le_rfl hU₀_nv
    obtain ⟨c_m, hc_m⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hU₀_nv' s_U₀
    obtain ⟨b₀, p_m, hbp⟩ :=
      isLocalization_clear_denom a₀ (ctx.hV.isLocalization_basicOpen a₀) c_m
    let b_m : Γ(X.U_ab.toScheme, ctx.V') :=
      X.U_ab.toScheme.presheaf.map (homOfLE hV'_le_V).op b₀
    have hres_eq : X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op (a ^ p_m) • s_U₀ =
        X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op b_m • s₂_U₀ := by
      have ha_res_U₀ : X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op (a ^ p_m) =
          X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V).op (a₀ ^ p_m) := by
        rw [map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        have hcomp : ((homOfLE hV'_le_V).op ≫ (homOfLE hU₀_V').op : op ctx.V ⟶ op U₀) = (homOfLE hU₀_V).op := rfl
        rw [hcomp, ← map_pow]
      have hb_res_U₀ : X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op b_m =
          X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V).op b₀ := by
        dsimp only [b_m]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
      rw [ha_res_U₀, hb_res_U₀, ← hc_m, smul_smul]
      change (algebraMap Γ(X.U_ab.toScheme, ctx.V) Γ(X.U_ab.toScheme, U₀) (a₀ ^ p_m) * c_m) • s₂_U₀ =
        algebraMap Γ(X.U_ab.toScheme, ctx.V) Γ(X.U_ab.toScheme, U₀) b₀ • s₂_U₀
      rw [hbp]
    have hscheme_rel : puncturedFun T I (compat.qExp a) ^ p_m • ctx.globalMinor m =
        puncturedFun T I (compat.qExp b_m) • ctx.globalMinor i₂ := by
      apply sub_eq_zero.mp
      refine eq_zero_of_res_eq_zero L_f (W₀ := ι_f ⁻¹ᵁ U₀) ⟨η, hη_a₀⟩ ?_
      have h_res_global (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
          L_f.presheaf.map (ι_f ⁻¹ᵁ U₀).leTop.op (ctx.globalMinor m') =
            ι_f.pullbackSectionsLE L_X U₀ (ι_f ⁻¹ᵁ U₀) le_rfl (L_X.presheaf.map (homOfLE hU₀_V').op (ctx.localMinor m')) := by
        dsimp only [RMChartMinorCtx.globalMinor]; rw [pullbackSectionTop_eq]
        change ((Scheme.Modules.pullback ι_f).obj L_X).presheaf.map (ι_f ⁻¹ᵁ U₀).leTop.op
            (ι_f.pullbackSectionsLE L_X ctx.V' ⊤ ctx.htop_V' (ctx.localMinor m')) = _
        rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map ι_f L_X ctx.V'
          (ι_f ⁻¹ᵁ U₀) ((ι_f ⁻¹ᵁ U₀).leTop.le.trans ctx.htop_V') (homOfLE hU₀_V') le_rfl (ctx.localMinor m')]
      have h_res_q (x : Γ(X.U_ab.toScheme, ctx.V')) :
          U_f.presheaf.map (ι_f ⁻¹ᵁ U₀).leTop.op (puncturedFun T I (compat.qExp x)) =
            (ι_f.appLE U₀ (ι_f ⁻¹ᵁ U₀) le_rfl).hom (X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op x) := by
        rw [← compat.hq_pull x, appLE_res ι_f hU₀_V' le_rfl x]; rfl
      have hpf_pow : puncturedFun T I (compat.qExp a) ^ p_m = puncturedFun T I (compat.qExp (a ^ p_m)) := by
        change (((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom) (compat.qExp a) ^ p_m =
          (((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom) (compat.qExp (a ^ p_m))
        rw [map_pow, map_pow]
      rw [map_sub, Scheme.Modules.map_smul, Scheme.Modules.map_smul, hpf_pow,
        h_res_q (a ^ p_m), h_res_q b_m, h_res_global m, h_res_global i₂]
      change ((ι_f.appLE U₀ _ le_rfl).hom (X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op (a ^ p_m)) •
          ι_f.pullbackSectionsLE L_X U₀ (ι_f ⁻¹ᵁ U₀) le_rfl s_U₀) -
        ((ι_f.appLE U₀ _ le_rfl).hom (X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op b_m) •
          ι_f.pullbackSectionsLE L_X U₀ (ι_f ⁻¹ᵁ U₀) le_rfl s₂_U₀) = 0
      rw [← (ι_f.pullbackSectionsLE L_X U₀ _ le_rfl).map_smulₛₗ,
        ← (ι_f.pullbackSectionsLE L_X U₀ _ le_rfl).map_smulₛₗ, hres_eq, sub_self]
    have h_q0 : compat.qExp a * (compat.qExp a ^ p_m * compat.h_T m -
        compat.qExp b_m * compat.h_T i₂) = 0 := by
      have h_map : TateCuspData.mapFormalQSeries compat.φ_unr
          (compat.qExp a * (compat.qExp a ^ p_m * compat.h_T m -
            compat.qExp b_m * compat.h_T i₂)).1.1 = 0 := by
        refine formalQSeries_eq_zero_of_eventually_atImInfty ?_
        filter_upwards [compat.hq_eval a, compat.hq_eval b_m, compat.h_minor_eval m,
          compat.h_minor_eval i₂] with τ ⟨hτa, ha_ev⟩ ⟨_, hb_ev⟩
          ⟨hτm, u_τ, hu_τ, hm_ev⟩ ⟨_, u_τ₂, hu_τ₂, hi₂_ev⟩
        dsimp only at ha_ev hb_ev hu_τ hu_τ₂ hm_ev hi₂_ev
        let q := X.ηU (compat.τ_cusp τ)
        have hu_eq : (u_τ : ℂ) = (u_τ₂ : ℂ) := hu_τ.2.unique hu_τ₂.2
        rw [← hu_eq] at hi₂_ev
        let _ : New.AddObj ((rmAbelianScheme X).baseChange q).toOver := liftAddObjRM X q
        have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
        have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q
        let _ : Module ℂ Γ((hodgeLinePow ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F) 1).obj, ⊤) :=
          Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
        let _ : Module ℂ Γ((hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F)).obj, ⊤) :=
          Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
        let _ : Module ℂ Γ((Scheme.Modules.pullback q).obj L_X, ⊤) :=
          Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
        let θ₀ : ℂ := rmLevelThetaCoord (P.t cl) e_pol n r (compat.τ_cusp τ) ctx.m₀ 0
        let ev (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) : ℂ :=
          hodgeLinePowComplexEval (X.u (compat.τ_cusp τ)) (rmZeroSectionEq X (compat.τ_cusp τ))
            (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
            (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom.app ⊤)
              ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F) ℂ q).hom.app ⊤
                (q.pullbackSectionsLE L_X ctx.V' ⊤
                  ((landsIn_iff_preimage_eq_top_gen q ctx.V').mp hτm).ge (ctx.localMinor m'))))
        have h_eq_ℂ : ofSection a (.of ℂ) q * (ofSection a (.of ℂ) q ^ p_m *
            ((compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * ev m) -
            ofSection b_m (.of ℂ) q * ((compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * ev i₂)) = 0 := by
          by_cases ha0 : ofSection a (.of ℂ) q = 0
          · simp [ha0]
          · have ha₀_ne : ofSection a₀ (.of ℂ) q ≠ 0 := by rwa [← ofSection_res_eq hV'_le_V q hτa a₀]
            have hqV : New.LandsIn q ctx.V := fun x hx ↦ hV'_le_V (hτa hx)
            have hqU₀ : New.LandsIn q U₀ := mem_basicOpen_of_ofSection_ne_zero q hqV ha₀_ne
            have hqU₀_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ U₀ :=
              ((landsIn_iff_preimage_eq_top q U₀).mp hqU₀).ge
            have hqV'_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ ctx.V' :=
              ((landsIn_iff_preimage_eq_top q ctx.V').mp hτm).ge
            have h_pb_smul (c_r : Γ(X.U_ab.toScheme, ctx.V'))
                (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
                q.pullbackSectionsLE L_X U₀ ⊤ hqU₀_top
                  (X.U_ab.toScheme.presheaf.map (homOfLE hU₀_V').op c_r •
                    L_X.presheaf.map (homOfLE hU₀_V').op (ctx.localMinor m')) =
                ofSection c_r (.of ℂ) q • q.pullbackSectionsLE L_X ctx.V' ⊤ hqV'_top (ctx.localMinor m') := by
              rw [pullbackSectionsLE_smul_ofSection, ofSection_res_eq hU₀_V' q hqU₀ c_r,
                Scheme.Hom.pullbackSectionsLE_map q L_X ctx.V' ⊤ hqV'_top (homOfLE hU₀_V') hqU₀_top
                  (ctx.localMinor m')]
            have hsec_eq := congrArg (q.pullbackSectionsLE L_X U₀ ⊤ hqU₀_top) hres_eq
            rw [h_pb_smul (a ^ p_m) m, h_pb_smul b_m i₂] at hsec_eq
            have hmap_ev := congrArg (fun sec : Γ((Scheme.Modules.pullback q).obj L_X, ⊤) ↦
              hodgeLinePowComplexEval (X.u (compat.τ_cusp τ)) (rmZeroSectionEq X (compat.τ_cusp τ))
                (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
                (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom.app ⊤)
                  ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                    (Module.finrank ℚ F) ℂ q).hom.app ⊤ sec))) hsec_eq
            erw [hom_app_smul_specC, hom_app_smul_specC, hom_app_smul_specC,
              hom_app_smul_specC, LinearMap.map_smul, LinearMap.map_smul] at hmap_ev
            rw [smul_eq_mul, smul_eq_mul] at hmap_ev
            change ofSection (a ^ p_m) (.of ℂ) q * ev m = ofSection b_m (.of ℂ) q * ev i₂ at hmap_ev
            have ha_pow_ℂ : ofSection (a ^ p_m) (.of ℂ) q = ofSection a (.of ℂ) q ^ p_m := by
              rw [ofSection_eq hτa, ofSection_eq hτa, map_pow]
            rw [ha_pow_ℂ] at hmap_ev
            calc ofSection a (.of ℂ) q * (ofSection a (.of ℂ) q ^ p_m *
                  ((compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * ev m) -
                  ofSection b_m (.of ℂ) q * ((compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * ev i₂))
                = ofSection a (.of ℂ) q * ((compat.C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2) *
                    (ofSection a (.of ℂ) q ^ p_m * ev m - ofSection b_m (.of ℂ) q * ev i₂) := by ring
              _ = 0 := by rw [hmap_ev, sub_self, mul_zero]
        have h_eval_lhs : QSeriesEvalP3 (TateCuspData.mapFormalQSeries compat.φ_unr
            (compat.qExp a * (compat.qExp a ^ p_m * compat.h_T m -
              compat.qExp b_m * compat.h_T i₂)).1.1) τ 0 := by
          have h_expand : TateCuspData.mapFormalQSeries compat.φ_unr
              (compat.qExp a * (compat.qExp a ^ p_m * compat.h_T m -
                compat.qExp b_m * compat.h_T i₂)).1.1 =
              TateCuspData.mapFormalQSeries compat.φ_unr (compat.qExp a).1.1 *
                ((TateCuspData.mapFormalQSeries compat.φ_unr (compat.qExp a).1.1) ^ p_m *
                  TateCuspData.mapFormalQSeries compat.φ_unr (compat.h_T m).1.1 -
                  TateCuspData.mapFormalQSeries compat.φ_unr (compat.qExp b_m).1.1 *
                    TateCuspData.mapFormalQSeries compat.φ_unr (compat.h_T i₂).1.1) := by
            simp only [Subring.coe_mul, SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub,
              map_mul, map_sub, map_pow]
          rw [h_expand, ← h_eq_ℂ]
          exact qSeriesEvalP3_mul ha_ev (qSeriesEvalP3_sub_p3
            (qSeriesEvalP3_mul (qSeriesEvalP3_pow ha_ev p_m) hm_ev) (qSeriesEvalP3_mul hb_ev hi₂_ev))
        exact h_eval_lhs
      apply Subtype.ext; apply Subtype.ext; ext ν; apply compat.hφ_unr_inj
      have hν := congrArg (fun g : FormalQSeries F M_hi ℂ ↦ g.coeff ν) h_map
      change compat.φ_unr ((compat.qExp a * (compat.qExp a ^ p_m * compat.h_T m -
          compat.qExp b_m * compat.h_T i₂)).1.1.coeff ν) = 0 at hν
      simpa only [ZeroMemClass.coe_zero, FormalQSeries.coeff_zero, map_zero] using hν
    exact ⟨b_m, p_m, hscheme_rel, sub_eq_zero.mp ((mul_eq_zero.mp h_q0).resolve_left ha_ne_T)⟩
  choose b p hscheme hT using h_minor_rel
  intro j k
  let pf : T →+* Γ(U_f, ⊤) :=
    ((formalPunctured T I).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom
  have hcancel : pf (compat.qExp a) ^ (p j + p k) * pf (compat.h_T i₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hqa_ne_Uf) hi₂
  refine eq_of_smul_eq_of_ne_zero L_f hcancel ?_
  have hT_r (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      pf (compat.qExp a) ^ p m * pf (compat.h_T m) =
        pf (compat.qExp (b m)) * pf (compat.h_T i₂) := by
    simpa only [pf, map_mul, map_pow] using congrArg pf (hT m)
  have hscheme' (m' : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) :
      pf (compat.qExp a) ^ p m' • ctx.globalMinor m' = pf (compat.qExp (b m')) • ctx.globalMinor i₂ :=
    hscheme m'
  calc (pf (compat.qExp a) ^ (p j + p k) * pf (compat.h_T i₂)) • (pf (compat.h_T k) • ctx.globalMinor j)
      = (pf (compat.qExp a) ^ p k * pf (compat.h_T k) * pf (compat.h_T i₂)) • (pf (compat.qExp a) ^ p j • ctx.globalMinor j) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • ctx.globalMinor j) ?_; rw [pow_add]; ring
    _ = (pf (compat.qExp (b k)) * pf (compat.h_T i₂) * pf (compat.h_T i₂)) • (pf (compat.qExp (b j)) • ctx.globalMinor i₂) := by
          rw [hT_r k, hscheme' j]
    _ = (pf (compat.qExp (b j)) * pf (compat.h_T i₂) * pf (compat.h_T i₂)) • (pf (compat.qExp (b k)) • ctx.globalMinor i₂) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • ctx.globalMinor i₂) ?_; ring
    _ = (pf (compat.qExp a) ^ p j * pf (compat.h_T j) * pf (compat.h_T i₂)) • (pf (compat.qExp a) ^ p k • ctx.globalMinor k) := by
          rw [← hT_r j, ← hscheme' k]
    _ = (pf (compat.qExp a) ^ (p j + p k) * pf (compat.h_T i₂)) • (pf (compat.h_T j) • ctx.globalMinor k) := by
          rw [smul_smul, smul_smul]; refine congrArg (· • ctx.globalMinor k) ?_; rw [pow_add]; ring
end MinorRelMain
end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
