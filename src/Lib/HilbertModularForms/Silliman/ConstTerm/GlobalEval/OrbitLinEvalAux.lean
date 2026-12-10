module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ComplexMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Mathlib.Tactic.HaveI

/-!
# Helper Lemmas for Global `OrbitG0` Complex Fiber Evaluation (`GlobalEval/OrbitLinEvalAux`)

1. `semilinearFiberAut_of_specKIso`: `Aut(ℂ/K)`-invariance of any `Spec K`-base-changed iso.
2. `rmPullbackTriv_comp_pullback`: compatibility of `rmPullbackTriv` with pullback along `f`.
3. `linωInvHom_mkOrbitHodgeLinearization`: `linωInvHom` of `mkOrbitHodgeLinearization` equals
   `(orbitBetaIso D h).hom`.
4. `yOrbComplexUnifData`, `yOrbAbelianComplexPt_comp_orbToAbelian₀`, `orbitTriv₀`, and
   `yOrbAbelianComplexPt_act_orbDiaMat`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section GenericOrbitHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Any `Spec (.of K)`-isomorphism `eK : B|_{pK} ≅ A|_{pK}` base-changes along `specAlgMap K ℂ`
to an `Aut(ℂ/K)`-invariant complex fiber isomorphism `B|_{η_W} ≅ A|_{η_W}`. -/
lemma semilinearFiberAut_of_specKIso {W : Scheme.{0}} [IsIntegral W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (B A : AbelianScheme W)
    (eK : B.baseChange (eSpec.inv ≫ genericPt W) ≅ A.baseChange (eSpec.inv ≫ genericPt W))
    (σ : ℂ ≃ₐ[K] ℂ) :
    let pK := eSpec.inv ≫ genericPt W
    let eℂ : B.baseChange (genericComplexPt eSpec) ≅ A.baseChange (genericComplexPt eSpec) :=
      (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).symm ≪≫
        (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso eK ≪≫
        abelianBaseChangeCompIso A pK (specAlgMap K ℂ)
    semilinearFiberAut B (autSpec_comp_genericComplexPt eSpec σ) ≫
        (AbelianScheme.toOverHom eℂ.hom).left =
      (AbelianScheme.toOverHom eℂ.hom).left ≫
        semilinearFiberAut A (autSpec_comp_genericComplexPt eSpec σ) := by
  intro pK eℂ
  let η_W : Spec (.of ℂ) ⟶ W := specAlgMap K ℂ ≫ pK
  let hσ : New.specMap σ.toRingHom ≫ η_W = η_W := autSpec_comp_genericComplexPt eSpec σ
  have hB_inv_fst : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
        BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) ≫ BoundaryFrame.bcFst B pK =
      BoundaryFrame.bcFst B η_W := abelianBaseChangeCompIso_inv_left_comp_bcFst B pK (specAlgMap K ℂ)
  have hB_inv_snd : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
        BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) ≫ BoundaryFrame.bcSnd B pK =
      BoundaryFrame.bcSnd B η_W ≫ specAlgMap K ℂ := by
    have h1 : BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) ≫ BoundaryFrame.bcSnd B pK =
        BoundaryFrame.bcSnd (B.baseChange pK) (specAlgMap K ℂ) ≫ specAlgMap K ℂ := pullback.condition
    have hw : (AbelianScheme.toOverHom (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
        BoundaryFrame.bcSnd (B.baseChange pK) (specAlgMap K ℂ) = BoundaryFrame.bcSnd B η_W := Over.w _
    rw [h1, ← Category.assoc _ (BoundaryFrame.bcSnd (B.baseChange pK) (specAlgMap K ℂ)), hw]
  have hB_fix : semilinearFiberAut B hσ ≫
        (AbelianScheme.toOverHom (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
        BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) =
      (AbelianScheme.toOverHom (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
        BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) := by
    refine bc_hom_ext ?_ ?_
    · calc (semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom
              (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
            BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ)) ≫ BoundaryFrame.bcFst B pK
          = semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom
              (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
            BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) ≫ BoundaryFrame.bcFst B pK := by
              simp only [Category.assoc]
        _ = semilinearFiberAut B hσ ≫ BoundaryFrame.bcFst B η_W := by rw [hB_inv_fst]
        _ = BoundaryFrame.bcFst B η_W := semilinearFiberAut_fst B hσ
        _ = _ := by rw [← hB_inv_fst, Category.assoc]
    · calc (semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom
              (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
            BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ)) ≫ BoundaryFrame.bcSnd B pK
          = semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom
              (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
            BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) ≫ BoundaryFrame.bcSnd B pK := by
              simp only [Category.assoc]
        _ = semilinearFiberAut B hσ ≫ BoundaryFrame.bcSnd B η_W ≫ specAlgMap K ℂ := by rw [hB_inv_snd]
        _ = BoundaryFrame.bcSnd B η_W ≫ New.specMap σ.toRingHom ≫ specAlgMap K ℂ := by
              rw [← Category.assoc, semilinearFiberAut_snd, Category.assoc]
        _ = BoundaryFrame.bcSnd B η_W ≫ specAlgMap K ℂ :=
              congrArg (BoundaryFrame.bcSnd B η_W ≫ ·) (autSpec_hom_specAlgMap σ)
        _ = _ := by rw [← hB_inv_snd, Category.assoc]
  let eℂ' : B.baseChange η_W ≅ A.baseChange η_W :=
    (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).symm ≪≫
      (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso eK ≪≫
      abelianBaseChangeCompIso A pK (specAlgMap K ℂ)
  have heℂ_fst : (AbelianScheme.toOverHom eℂ'.hom).left ≫ BoundaryFrame.bcFst A η_W =
      (AbelianScheme.toOverHom (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
        BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ) ≫
        (AbelianScheme.toOverHom eK.hom).left ≫ BoundaryFrame.bcFst A pK := by
    change (AbelianScheme.toOverHom ((abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv ≫
        BoundaryFrame.baseChangeMap (specAlgMap K ℂ) eK.hom ≫
        (abelianBaseChangeCompIso A pK (specAlgMap K ℂ)).hom)).left ≫ BoundaryFrame.bcFst A η_W = _
    simp only [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
    rw [abelianBaseChangeCompIso_hom_left_comp_bcFst A pK (specAlgMap K ℂ),
      ← Category.assoc _ (BoundaryFrame.bcFst (A.baseChange pK) (specAlgMap K ℂ)),
      baseChangeMap_left_comp_bcFst, Category.assoc]
  change semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom eℂ'.hom).left =
    (AbelianScheme.toOverHom eℂ'.hom).left ≫ semilinearFiberAut A hσ
  refine bc_hom_ext ?_ ?_
  · calc (semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom eℂ'.hom).left) ≫ BoundaryFrame.bcFst A η_W
        = semilinearFiberAut B hσ ≫ ((AbelianScheme.toOverHom eℂ'.hom).left ≫ BoundaryFrame.bcFst A η_W) :=
            Category.assoc _ _ _
      _ = (semilinearFiberAut B hσ ≫ (AbelianScheme.toOverHom
            (abelianBaseChangeCompIso B pK (specAlgMap K ℂ)).inv).left ≫
          BoundaryFrame.bcFst (B.baseChange pK) (specAlgMap K ℂ)) ≫
            (AbelianScheme.toOverHom eK.hom).left ≫ BoundaryFrame.bcFst A pK := by
            rw [heℂ_fst]; simp only [Category.assoc]
      _ = (AbelianScheme.toOverHom eℂ'.hom).left ≫ BoundaryFrame.bcFst A η_W := by
            rw [hB_fix, heℂ_fst]; simp only [Category.assoc]
      _ = ((AbelianScheme.toOverHom eℂ'.hom).left ≫ semilinearFiberAut A hσ) ≫ BoundaryFrame.bcFst A η_W := by
            rw [Category.assoc, semilinearFiberAut_fst]
  · have hw : (AbelianScheme.toOverHom eℂ'.hom).left ≫ BoundaryFrame.bcSnd A η_W = BoundaryFrame.bcSnd B η_W :=
      Over.w _
    rw [Category.assoc, Category.assoc, hw, semilinearFiberAut_snd, semilinearFiberAut_snd,
      ← Category.assoc, hw]

/-- Compatibility of `rmPullbackTriv` with pullback along `f : W₁ ⟶ W₂`. -/
lemma rmPullbackTriv_comp_pullback
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {W₁ W₂ : Scheme.{0}} (f : W₁ ⟶ W₂) (u : W₂ ⟶ X.U_ab.toScheme)
    (x : Spec (.of ℂ) ⟶ W₁) (τ : HilbertHalfSpace F) (hx : x ≫ f ≫ u = X.ηU τ) :
    let g := Module.finrank ℚ F
    let A₀ := (rmAbelianScheme X).baseChange u
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI := smooth_baseChange (rmAbelianScheme X) g u
    haveI := smooth_baseChange (rmAbelianScheme X) g (f ≫ u)
    haveI := smooth_baseChange A₀ g f
    haveI : Etale (AbelianScheme.toOverHom (abelianBaseChangeCompIso (rmAbelianScheme X) u f).inv).left :=
      isIso_toOverHom_of_isIso _
    (InvertibleSheaf.pullbackComp x f).inv.app (globalHodgeLine W₂ A₀ g) ≫
        (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f A₀ g).hom ≫
        (InvertibleSheaf.pullback x).map
          (hodgeIso_of_etaleIsog W₁ g (abelianBaseChangeCompIso (rmAbelianScheme X) u f).inv).hom ≫
        (rmPullbackTriv X (f ≫ u) x τ hx).hom =
      (rmPullbackTriv X u (x ≫ f) τ (by rw [Category.assoc]; exact hx)).hom := by
  intro g A₀
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) g u; have := smooth_baseChange (rmAbelianScheme X) g (f ≫ u)
  have := smooth_baseChange A₀ g f; have := smooth_baseChange A₀ g (x ≫ f)
  have := smooth_baseChange (A₀.baseChange f) g x
  have := smooth_baseChange ((rmAbelianScheme X).baseChange (f ≫ u)) g x
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  let e_uh := abelianBaseChangeCompIso (rmAbelianScheme X) u f
  let hx' : (x ≫ f) ≫ u = X.ηU τ := by rw [Category.assoc]; exact hx
  let eA₁' := abelianBaseChangeCompIso (rmAbelianScheme X) u (x ≫ f) ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange hx')
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) (f ≫ u) x ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange hx)
  have : Etale (AbelianScheme.toOverHom e_uh.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap x e_uh.inv)).left :=
    etale_baseChangeMap x e_uh.inv
  have : Etale (AbelianScheme.toOverHom (abelianBaseChangeCompIso A₀ f x).hom).left :=
    isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₁'.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₂.inv).left := isIso_toOverHom_of_isIso _
  have hdbl := abelianBaseChangeCompIso_double_eq (rmAbelianScheme X) u f x hx' hx
  have hcomp_ab : eA₂.inv ≫ BoundaryFrame.baseChangeMap x e_uh.inv ≫
        (abelianBaseChangeCompIso A₀ f x).hom = eA₁'.inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
    simpa only [eA₁', eA₂, Iso.trans_hom, Category.assoc] using hdbl
  have : Etale (AbelianScheme.toOverHom
      (BoundaryFrame.baseChangeMap x e_uh.inv ≫ (abelianBaseChangeCompIso A₀ f x).hom)).left :=
    etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom
      (eA₂.inv ≫ BoundaryFrame.baseChangeMap x e_uh.inv ≫ (abelianBaseChangeCompIso A₀ f x).hom)).left :=
    etale_toOverHom_comp _ _
  have hcomp_iso : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (abelianBaseChangeCompIso A₀ f x).hom).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (BoundaryFrame.baseChangeMap x e_uh.inv)).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁'.inv).hom := by
    have h1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g
      (BoundaryFrame.baseChangeMap x e_uh.inv) (abelianBaseChangeCompIso A₀ f x).hom)
    have h2 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₂.inv
      (BoundaryFrame.baseChangeMap x e_uh.inv ≫ (abelianBaseChangeCompIso A₀ f x).hom))
    dsimp only [Iso.trans_hom] at h1 h2
    rw [← Category.assoc, ← h1, ← h2]
    exact congrArg Iso.hom (hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g hcomp_ab)
  have hbc := globalHodgeLineBaseChangeIso_comp f x A₀ g
  have hnat := globalHodgeLineBaseChangeIso_natural x g e_uh.inv
  let : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver :=
    New.pullbackAddObj (A := X.A_U) (X.ηU τ)
  let tail := (globalHodgeLineSpecIso ((rmAbelianScheme X).baseChange (X.ηU τ)) g).hom ≫
    (hodgeLineComplexIso (X.u τ) (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ) g
      card_infinitePlace_eq_finrank).symm.hom
  dsimp only [rmPullbackTriv, Iso.trans_hom]
  change (InvertibleSheaf.pullbackComp x f).inv.app (globalHodgeLine W₂ A₀ g) ≫
        (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f A₀ g).hom ≫
        (InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W₁ g e_uh.inv).hom ≫
        (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X).baseChange (f ≫ u)) g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ tail =
      (globalHodgeLineBaseChangeIso (x ≫ f) A₀ g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁'.inv).hom ≫ tail
  calc (InvertibleSheaf.pullbackComp x f).inv.app (globalHodgeLine W₂ A₀ g) ≫
        (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f A₀ g).hom ≫
        ((InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W₁ g e_uh.inv).hom ≫
          (globalHodgeLineBaseChangeIso x ((rmAbelianScheme X).baseChange (f ≫ u)) g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ tail
      = ((InvertibleSheaf.pullbackComp x f).inv.app (globalHodgeLine W₂ A₀ g) ≫
          (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f A₀ g).hom ≫
          (globalHodgeLineBaseChangeIso x (A₀.baseChange f) g).hom) ≫
        ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (BoundaryFrame.baseChangeMap x e_uh.inv)).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom) ≫ tail := by
        rw [hnat]; simp only [Category.assoc]; rfl
    _ = (globalHodgeLineBaseChangeIso (x ≫ f) A₀ g).hom ≫
        ((hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (abelianBaseChangeCompIso A₀ f x).hom).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (BoundaryFrame.baseChangeMap x e_uh.inv)).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom) ≫ tail := by
        rw [← hbc]; simp only [Category.assoc]
    _ = _ := by rw [hcomp_iso]

lemma linωInvHom_mkOrbitHodgeLinearization
    {P : PolarizationData F} {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    {he : IsOddPolChoice (P.t c) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O)}
    {C : RMLevelClosure (P.t c) he hn hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i ιO}
    {X : RMConcreteFamily (P.t c) he hn hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i ιO C}
    {W : Scheme.{0}} [IsIntegral W] [IsNormalScheme W] [IsLocallyNoetherian W]
    {u₀ : W ⟶ X.U_ab.toScheme} {G : Type} [Group G] {σW : G →* Aut W}
    {K : Type} [Field K] [Algebra K ℂ] {eSpec : Spec W.functionField ≅ Spec (.of K)}
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    linωInvHom (mkOrbitHodgeLinearization D) h = (orbitBetaIso D h).hom := by
  apply ObjectProperty.hom_ext
  dsimp only [linωInvHom, mkOrbitHodgeLinearization]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl

end GenericOrbitHelpers

section OrbitUnifAndTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Unshifted holomorphic uniformisation data on `yOrbComplexScheme U.G 𝔫 o`. -/
def yOrbComplexUnifData (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) :
    ComplexUniformisationData F (yOrbComplexScheme U.G 𝔫 o) ⊤ (yOrbComplexBase U.G 𝔫 o) where
  η τ := topLift (yOrbComplexPtC U.G 𝔫 o τ)
  h_over τ := by rw [topLift_comp_ι, yOrbComplexPtC_base]
  h_hol z₀ hz₀ := by
    have hfun : (fun z : InfinitePlace F → ℂ ↦
          topLift (yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w))) ≫
            (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) =
        fun z ↦ yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w)) :=
      funext fun _ ↦ topLift_comp_ι _
    rw [hfun]; exact holomorphicAt_yOrbComplexPtC U.G 𝔫 o hz₀
  h_imm z₀ hz₀ := by
    have hfun : (fun z : InfinitePlace F → ℂ ↦
          topLift (yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w))) ≫
            (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) =
        fun z ↦ yOrbComplexPtC U.G 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w)) :=
      funext fun _ ↦ topLift_comp_ι _
    rw [hfun]; exact isHolomorphicImmersionAt_yOrbComplexPtC U.G 𝔫 o hz₀
  h_dense := by
    have hrng : (fun τ : HilbertHalfSpace F ↦
          (topLift (yOrbComplexPtC U.G 𝔫 o τ) ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) specCPt) =
        fun τ ↦ yOrbComplexPtC U.G 𝔫 o τ specCPt := funext fun _ ↦ by rw [topLift_comp_ι]
    rw [hrng]; exact dense_yOrbComplexPtC U.G 𝔫 o

theorem yOrbAbelianComplexPt_comp_orbToAbelian₀ (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫)
    (τ : HilbertHalfSpace F) :
    yOrbAbelianComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ ≫ orbToAbelian₀ U o =
      (U.G.X (orbitBaseClass 𝔫 o)).ηU τ := by
  let c₀ := orbitBaseClass 𝔫 o
  dsimp only [orbToAbelian₀]
  rw [← Category.assoc, yOrbAbelianComplexPt_comp_orbToAbelian, etaU_comp_eqToHom U (orbitClass_one 𝔫 c₀)]
  dsimp only [orbitElem]; rw [orbitRep_one, one_mul]
  have hker : orbitG0Rep U.G 𝔫 c₀ 1 ∈ orbitCore U.G 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, mk_orbitG0Rep]
  obtain ⟨s, hs, γ_c, hγ_c, hEq⟩ :=
    orbitCoreSubgroup_conj_decomp P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hker 1
  rw [orbitRep_one, one_mul, inv_one, mul_one] at hEq; rw [orbitClass_one] at hγ_c
  rw [hEq, mul_smul, posCongrScalar_smul_eq 𝔫 hs]
  exact (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P (U.G.he c₀) odd_one (U.G.hr c₀)
    (U.G.hr3 c₀) (U.G.hpad c₀) (U.G.i c₀) 𝔫 (U.G.isUnit_card_base c₀) (U.G.X c₀) hγ_c τ).1

/-- Canonical complex fiber trivialization of `orbitω₀ U o` at `yOrbAbelianComplexPt U.G 𝔫 c₀ τ`. -/
def orbitTriv₀ (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) (τ : HilbertHalfSpace F) :
    (InvertibleSheaf.pullback (yOrbAbelianComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ)).obj (orbitω₀ U o) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  let c₀ := orbitBaseClass 𝔫 o
  letI := U.G.instFin2 c₀
  rmPullbackTriv (U.G.X c₀) (orbToAbelian₀ U o) (yOrbAbelianComplexPt U.G 𝔫 c₀ τ) τ
    (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)

/-- Point action of `(yOrbAbelianActμ U.G 𝔫 c₀ h⁻¹)` on `yOrbAbelianComplexPt` via `orbDiaMat`. -/
theorem yOrbAbelianComplexPt_act_orbDiaMat (U : TrueSetup P p 𝔫) (c₀ : NarrowClassGroup F)
    (h : OrbitG0 U.G 𝔫 c₀) (τ : HilbertHalfSpace F) :
    yOrbAbelianComplexPt U.G 𝔫 c₀ τ ≫ (yOrbAbelianActμ U.G 𝔫 c₀ h⁻¹).asIso.hom =
      yOrbAbelianComplexPt U.G 𝔫 c₀ (orbDiaMat U c₀ h • τ) := by
  rw [yOrbAbelianComplexPt_act, orbDiaMat_smul_eq]

end OrbitUnifAndTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
