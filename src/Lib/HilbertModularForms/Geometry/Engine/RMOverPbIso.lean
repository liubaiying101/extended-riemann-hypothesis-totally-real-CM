module

public import Lib.HilbertModularForms.Geometry.Engine.RMFiberMap
public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

noncomputable def xshFrobPow (X : Scheme.{0}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | r + 1 => xshFrobPow X p hX r ≫ xshFrobenius X p hX

noncomputable def xshPowIterRingHom (R : CommRingCat.{0}) (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) :
    ℕ → (R ⟶ R)
  | 0 => 𝟙 R
  | r + 1 => (xshPowIterRingHom R p hR r) ≫ CommRingCat.ofHom (xshPowRingHom R p hR)

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma xshPowIterRingHom_apply {R : CommRingCat.{0}} {p : ℕ} [Fact p.Prime] (hR : (p : R) = 0)
    (r : ℕ) (x : R) : xshPowIterRingHom R p hR r x = x ^ (p ^ r) := by
  induction r with
  | zero => simp [xshPowIterRingHom]
  | succ r ih =>
    change (xshPowRingHom R p hR) (xshPowIterRingHom R p hR r x) = _
    rw [ih]
    change (x ^ p ^ r) ^ p = x ^ p ^ (r + 1)
    rw [← pow_mul, pow_succ]

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma xshFrobPow_naturality {X Y : Scheme.{0}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (f : X ⟶ Y) (r : ℕ) :
    xshFrobPow X p hX r ≫ f = f ≫ xshFrobPow Y p hY r := by
  induction r with
  | zero => simp [xshFrobPow]
  | succ r ih =>
    simp only [xshFrobPow, Category.assoc]
    rw [xsh_frobenius_naturality hX hY f, ← Category.assoc, ih, Category.assoc]

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma xsh_Spec_map_powIter (R : CommRingCat.{0}) (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)
    (r : ℕ) :
    specMap (xshPowIterRingHom R p hR r).hom =
      xshFrobPow (Spec R) p (by simpa using congr((Scheme.ΓSpecIso R).inv $hR)) r := by
  induction r with
  | zero => simp [xshPowIterRingHom, xshFrobPow, specMap]; rfl
  | succ r ih =>
    simp only [xshPowIterRingHom, xshFrobPow, CommRingCat.hom_comp, specMap]
    change Spec.map (xshPowIterRingHom R p hR r ≫ CommRingCat.ofHom (xshPowRingHom R p hR)) = _
    rw [Spec.map_comp]
    have hx := xsh_Spec_map_powRingHom R p hR
    dsimp [specMap] at hx
    rw [hx]
    change _ ≫ specMap (xshPowIterRingHom R p hR r).hom = _
    rw [ih]
    have hnat := xshFrobPow_naturality
      (by simpa using congr((Scheme.ΓSpecIso R).inv $hR))
      (by simpa using congr((Scheme.ΓSpecIso R).inv $hR))
      (xshFrobenius (Spec R) p (by simpa using congr((Scheme.ΓSpecIso R).inv $hR))) r
    exact hnat.symm

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma xsh_picClass_pull_frobPow {k : Type} {l : ℕ} [Field k] [CharP k l] [Fact l.Prime]
    (X : Over (Spec (.of k))) {ι : Type} {L : LineBundle X.left ι} (hL : L.IsLinearSystem) (r : ℕ) :
    l ^ r • L.picClass = (L.pull (xshFrobPow X.left l (xsh_over_charP X) r)).picClass := by
  induction r generalizing L with
  | zero => simp [xshFrobPow]
  | succ r ih =>
    rw [pow_succ, mul_smul]
    change l ^ r • (l • L.picClass) = _
    rw [xsh_picClass_pull_frob X hL, ih (hL.pull _)]
    dsimp only [xshFrobPow]
    rw [LineBundle.pull_comp]

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma xsh_over_charP_of_hom {k : Type} {l : ℕ} [Field k] [CharP k l]
    {S : Scheme.{0}} (s : S ⟶ Spec (.of k)) : (l : Γ(S, ⊤)) = 0 :=
  xsh_over_charP (Over.mk s)

section
open scoped MonObj

lemma isMonHom_inv_of_iso {S : Scheme.{0}} {G H : Over S} [GrpObj G] [GrpObj H]
    (e : G ≅ H) [IsMonHom e.hom] : IsMonHom e.inv := by
  refine ⟨?_, ?_⟩
  · rw [← IsMonHom.one_hom (f := e.hom), Category.assoc, e.hom_inv_id, Category.comp_id]
  · have h_ten : (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) = 𝟙 (H ⊗ H) := by
      rw [tensorHom_comp_tensorHom, e.inv_hom_id, id_tensorHom_id]
    rw [← Category.id_comp μ[H], ← h_ten, Category.assoc, Category.assoc,
      ← Category.assoc (e.hom ⊗ₘ e.hom), ← IsMonHom.mul_hom (f := e.hom),
      Category.assoc μ[G], e.hom_inv_id, Category.comp_id]

lemma over_pullback_hom_ext {S T : Scheme.{0}} {t : T ⟶ S} {A : Over S}
    {W : Over T} {f g : W ⟶ (Over.pullback t).obj A}
    (h : f.left ≫ ((Over.mapPullbackAdj t).counit.app A).left =
      g.left ≫ ((Over.mapPullbackAdj t).counit.app A).left) : f = g := by
  apply Over.OverMorphism.ext
  exact (IsPullback.of_hasPullback A.hom t).hom_ext h (f.w.trans g.w.symm)

lemma pullbackComp_inv_counit {S T₁ T₂ : Scheme.{0}} (q : T₁ ⟶ T₂) (t : T₂ ⟶ S) (A : Over S) :
    ((Over.pullbackComp q t).inv.app A).left ≫
        ((Over.mapPullbackAdj (q ≫ t)).counit.app A).left =
      ((Over.mapPullbackAdj q).counit.app ((Over.pullback t).obj A)).left ≫
        ((Over.mapPullbackAdj t).counit.app A).left := by
  simp [Over.pullbackComp]

lemma eqToHom_pullback_counit {S T : Scheme.{0}} {t₁ t₂ : T ⟶ S} (h : t₁ = t₂) (A : Over S) :
    (eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A) h)).left ≫
        ((Over.mapPullbackAdj t₂).counit.app A).left =
      ((Over.mapPullbackAdj t₁).counit.app A).left := by
  subst h; simp

noncomputable def overPbIso {S T₁ T₂ : Scheme.{0}} (A : Over S)
    {q : T₁ ⟶ T₂} {t : T₂ ⟶ S} {t' : T₁ ⟶ S} (h : q ≫ t = t') :
    (Over.pullback q).obj ((Over.pullback t).obj A) ≅ (Over.pullback t').obj A :=
  (Over.pullbackComp q t).symm.app A ≪≫ eqToIso (congrArg (fun u ↦ (Over.pullback u).obj A) h)

lemma overPbIso_counit {S T₁ T₂ : Scheme.{0}} (A : Over S)
    {q : T₁ ⟶ T₂} {t : T₂ ⟶ S} {t' : T₁ ⟶ S} (h : q ≫ t = t') :
    (overPbIso A h).hom.left ≫ ((Over.mapPullbackAdj t').counit.app A).left =
      ((Over.mapPullbackAdj q).counit.app ((Over.pullback t).obj A)).left ≫
        ((Over.mapPullbackAdj t).counit.app A).left := by
  dsimp [overPbIso]
  rw [Category.assoc, eqToHom_pullback_counit h, pullbackComp_inv_counit q t A]

lemma overPbIso_inv_counit {S T₁ T₂ : Scheme.{0}} (A : Over S)
    {q : T₁ ⟶ T₂} {t : T₂ ⟶ S} {t' : T₁ ⟶ S} (h : q ≫ t = t') :
    (overPbIso A h).inv.left ≫
        ((Over.mapPullbackAdj q).counit.app ((Over.pullback t).obj A)).left ≫
        ((Over.mapPullbackAdj t).counit.app A).left =
      ((Over.mapPullbackAdj t').counit.app A).left := by
  rw [← overPbIso_counit A h, ← Category.assoc, ← Over.comp_left,
    (overPbIso A h).inv_hom_id, Over.id_left, Category.id_comp]

lemma over_pullback_add {T₁ T₂ : Scheme.{0}} (q : T₁ ⟶ T₂)
    {X Y : Over T₂} [New.AddObj Y] (f g : X ⟶ Y) :
    (Over.pullback q).map (f + g) = (Over.pullback q).map f + (Over.pullback q).map g := by
  delta pullbackAddObj
  rw [Functor.map_add']

lemma over_pullback_zero {T₁ T₂ : Scheme.{0}} (q : T₁ ⟶ T₂)
    {X Y : Over T₂} [New.AddObj Y] :
    (Over.pullback q).map (0 : X ⟶ Y) = 0 := by
  refine add_right_cancel (b := (Over.pullback q).map (0 : X ⟶ Y)) ?_
  rw [← over_pullback_add, zero_add, zero_add]

lemma overPbIso_naturality {S T₁ T₂ : Scheme.{0}} {A B : Over S} (f : A ⟶ B)
    {q : T₁ ⟶ T₂} {t : T₂ ⟶ S} {t' : T₁ ⟶ S} (h : q ≫ t = t') :
    (Over.pullback q).map ((Over.pullback t).map f) ≫ (overPbIso B h).hom =
      (overPbIso A h).hom ≫ (Over.pullback t').map f := by
  refine over_pullback_hom_ext ?_
  let h_nat {X₁ X₂ : Scheme.{0}} (g : X₁ ⟶ X₂) {U V : Over X₂} (m : U ⟶ V) :
      ((Over.pullback g).map m).left ≫ ((Over.mapPullbackAdj g).counit.app V).left =
        ((Over.mapPullbackAdj g).counit.app U).left ≫ m.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj g).counit.naturality m)
  simp only [Over.comp_left, Category.assoc]
  erw [overPbIso_counit B h]
  rw [h_nat t' f, ← Category.assoc _ ((Over.mapPullbackAdj t').counit.app A).left]
  erw [overPbIso_counit A h]
  rw [Category.assoc, ← Category.assoc _ ((Over.mapPullbackAdj q).counit.app _).left,
    h_nat q _, Category.assoc, h_nat t f]

lemma over_pullback_one_pbIso {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S)
    {q : T₁ ⟶ T₂} {t : T₂ ⟶ S} {t' : T₁ ⟶ S} (h : q ≫ t = t') :
    (Over.pullback q).map η[(A.baseChange t).toOver] ≫ (overPbIso A.toOver h).hom =
      (Over.homMk (pullback.snd (𝟙 T₂) q) rfl :
        (Over.pullback q).obj (𝟙_ (Over T₂)) ⟶ 𝟙_ (Over T₁)) ≫ η[(A.baseChange t').toOver] := by
  refine over_pullback_hom_ext ?_
  change ((Over.pullback q).map η[(A.baseChange t).toOver]).left ≫
      (overPbIso A.toOver h).hom.left ≫ ((Over.mapPullbackAdj t').counit.app A.toOver).left =
    (Over.homMk (pullback.snd (𝟙 T₂) q) rfl :
        (Over.pullback q).obj (𝟙_ (Over T₂)) ⟶ 𝟙_ (Over T₁)).left ≫
      η[(A.baseChange t').toOver].left ≫ ((Over.mapPullbackAdj t').counit.app A.toOver).left
  erw [overPbIso_counit A.toOver h]
  have h_nat := congrArg Over.Hom.left
    ((Over.mapPullbackAdj q).counit.naturality η[(A.baseChange t).toOver])
  change ((Over.pullback q).map η[(A.baseChange t).toOver]).left ≫
      ((Over.mapPullbackAdj q).counit.app (A.baseChange t).toOver).left =
    ((Over.mapPullbackAdj q).counit.app (𝟙_ (Over T₂))).left ≫
      η[(A.baseChange t).toOver].left at h_nat
  have h_counit_unit :
      ((Over.mapPullbackAdj q).counit.app (𝟙_ (Over T₂))).left =
        pullback.snd (𝟙 T₂) q ≫ q := by
    have hw := ((Over.mapPullbackAdj q).counit.app (𝟙_ (Over T₂))).w
    simpa using hw
  erw [← Category.assoc, h_nat, h_counit_unit, Category.assoc]
  change pullback.snd (𝟙 T₂) q ≫ q ≫ (A.baseChange t).zeroSection ≫
      ((Over.mapPullbackAdj t).counit.app A.toOver).left =
    (Over.homMk (pullback.snd (𝟙 T₂) q) rfl :
      (Over.pullback q).obj (𝟙_ (Over T₂)) ⟶ 𝟙_ (Over T₁)).left ≫
      (A.baseChange t').zeroSection ≫ ((Over.mapPullbackAdj t').counit.app A.toOver).left
  rw [A.zeroSection_baseChange t, A.zeroSection_baseChange t']
  change pullback.snd (𝟙 T₂) q ≫ q ≫ (pullback.lift (t ≫ A.zeroSection) (𝟙 T₂) _ ≫
      pullback.fst A.toOver.hom t) =
    pullback.snd (𝟙 T₂) q ≫ (pullback.lift (t' ≫ A.zeroSection) (𝟙 T₁) _ ≫
      pullback.fst A.toOver.hom t')
  erw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc q t A.zeroSection, h]

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshFiber_one_eq_zero [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {T : Scheme.{0}} (z : T ⟶ Xsh.U_sh.toScheme) :
    η[((rmShiftedAbelianScheme Xsh).baseChange z).toOver] = (0 : 𝟙_ (Over T) ⟶ xshFiber Xsh z) := by
  refine over_pullback_hom_ext ?_
  have h1 : η[((rmShiftedAbelianScheme Xsh).baseChange z).toOver].left ≫
      ((Over.mapPullbackAdj z).counit.app Xsh.A_U).left =
      z ≫ (rmShiftedAbelianScheme Xsh).zeroSection := by
    change ((rmShiftedAbelianScheme Xsh).baseChange z).zeroSection ≫
        pullback.fst (rmShiftedAbelianScheme Xsh).toOver.hom z = _
    rw [(rmShiftedAbelianScheme Xsh).zeroSection_baseChange z]
    exact pullback.lift_fst _ _ _
  have h0 : (0 : 𝟙_ (Over T) ⟶ xshFiber Xsh z).left ≫
      ((Over.mapPullbackAdj z).counit.app Xsh.A_U).left =
      z ≫ (rmShiftedAbelianScheme Xsh).zeroSection := by
    have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) z
    have hpt : hbc.pointEquiv (0 : 𝟙_ (Over T) ⟶ xshFiber Xsh z) = 0 := LinearEquiv.map_zero _
    have hpt_l := congrArg Over.Hom.left hpt
    change (0 : 𝟙_ (Over T) ⟶ xshFiber Xsh z).left ≫ _ =
      (0 : (Over.map z).obj (𝟙_ (Over T)) ⟶ Xsh.A_U).left at hpt_l
    rw [hpt_l]
    change (SemiCartesianMonoidalCategory.toUnit ((Over.map z).obj (𝟙_ (Over T))) ≫
      (AddMonObj.zero : 𝟙_ _ ⟶ Xsh.A_U)).left = _
    dsimp [Over.comp_left, Over.toUnit_left, Over.map_obj_hom, Over.tensorUnit_hom]
    rw [Category.id_comp]
    rfl
  exact h1.trans h0.symm

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma overPbIso_xsh_isAddMonHom [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {T₁ T₂ : Scheme.{0}} {q : T₁ ⟶ T₂} {t : T₂ ⟶ Xsh.U_sh.toScheme}
    {t' : T₁ ⟶ Xsh.U_sh.toScheme} (h : q ≫ t = t') :
    IsAddMonHom (overPbIso Xsh.A_U h).hom := by
  let hbc_t := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t
  let hbc_t' := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t'
  let hbc_q := isGroupBaseChange_counit (O := 𝓞 F) (A := xshFiber Xsh t) q
  let A_q := (Over.pullback q).obj (xshFiber Xsh t)
  have heq_obj : ∀ W : Over T₁, (Over.map t').obj W = (Over.map t).obj ((Over.map q).obj W) := by
    intro W
    have h_aux : ∀ {t'' : T₁ ⟶ Xsh.U_sh.toScheme} (hh : q ≫ t = t''),
        (Over.map t'').obj W = (Over.map t).obj ((Over.map q).obj W) := by
      rintro _ rfl; rfl
    exact h_aux h
  have h_pt : ∀ {W : Over T₁} (u : W ⟶ A_q),
      hbc_t'.pointEquiv (u ≫ (overPbIso Xsh.A_U h).hom) =
        eqToHom (heq_obj W) ≫ hbc_t.pointEquiv (hbc_q.pointEquiv u) := fun {W} u ↦ by
    apply Over.OverMorphism.ext
    simp only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left,
      Category.assoc]
    erw [overPbIso_counit Xsh.A_U h]
    change _ = (eqToHom (heq_obj W)).left ≫ u.left ≫ _
    have heq : (eqToHom (heq_obj W)).left = 𝟙 W.left := by
      have h_aux : ∀ {t'' : T₁ ⟶ Xsh.U_sh.toScheme} (_ : q ≫ t = t'')
          (e : (Over.map t'').obj W = (Over.map t).obj ((Over.map q).obj W)),
          (eqToHom e).left = 𝟙 W.left := by
        rintro _ rfl e; cases e; rfl
      exact h_aux h (heq_obj W)
    erw [heq, Category.id_comp]
  apply isAdditive_of_universal
  have h_sum := h_pt (CartesianMonoidalCategory.fst A_q A_q + CartesianMonoidalCategory.snd A_q A_q)
  have h_fst := h_pt (CartesianMonoidalCategory.fst A_q A_q)
  have h_snd := h_pt (CartesianMonoidalCategory.snd A_q A_q)
  apply hbc_t'.pointEquiv.injective
  rw [h_sum, LinearEquiv.map_add, LinearEquiv.map_add, AddMonObj.comp_add]
  dsimp only [A_q] at h_fst h_snd ⊢
  rw [LinearEquiv.map_add, h_fst, h_snd]


end

end Lib.HilbertModularForms.Geometry.Engine
