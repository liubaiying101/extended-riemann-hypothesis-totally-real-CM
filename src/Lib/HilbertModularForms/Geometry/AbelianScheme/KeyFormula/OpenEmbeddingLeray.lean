module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.Topology.Sheaves.Cech.Pullback
public import TauCeti.Topology.Sheaves.Cohomology.Pullback
public import TauCeti.Topology.Sheaves.Leray.Basic
public import TauCeti.Topology.Sheaves.Over
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Limits.Lattice
import TauCeti.Topology.Sheaves.ExtensionByZero

/-!
# Open-Embedding Leray Compatibility for Čech Pullback

Proves that for an open embedding `f : X ⟶ Y` of topological spaces:
1. `openEmbeddingPushforwardAdj`: `hf.functor.sheafPushforwardContinuous ⊣ (Opens.map f).sheafPushforwardContinuous`.
2. `openEmbedding_sheafPullback_preservesInjectiveObjects`: `(Opens.map f).sheafPullback` preserves
   injective sheaves of abelian groups.
3. `openEmbedding_cechPullback_leray`: dimension-shifting compatibility of `f.cechComplexPullback`
   with `TauCeti.Topology.homologyCechComplexIsoH` and `f.cohomologyPullback`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TauCeti TauCeti.CategoryTheory

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section OpenEmbeddingInjectives

lemma functor_obj_map_obj_le {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)
    (U : Opens Y) : hf.functor.obj ((Opens.map f).obj U) ≤ U :=
  SetLike.coe_subset_coe.mp (Set.image_preimage_subset f (U : Set Y))

lemma iSup_opensMap_eq_top {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)
    (hUcov : ⨆ i, U i = ⊤) : ⨆ i, (Opens.map f).obj (U i) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show f x ∈ ⨆ i, U i by rw [hUcov]; trivial)
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

/-- Adjunction `f_!^{res} ⊣ f_*` on abelian sheaves for an open embedding `f : X ⟶ Y`, where the
left adjoint is restriction `hf.functor.sheafPushforwardContinuous` (pushforward along the
open-image functor `hf.functor : Opens X ⥤ Opens Y`). -/
def openEmbeddingPushforwardAdj {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsOpenEmbedding f) :
    hf.functor.sheafPushforwardContinuous AddCommGrpCat.{0}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) ⊣
      (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        { toFun := fun α ↦ ⟨
            { app := fun U ↦ F.obj.map (homOfLE (functor_obj_map_obj_le hf U.unop)).op ≫
                α.hom.app (op ((Opens.map f).obj U.unop))
              naturality := fun U₁ U₂ i ↦ by
                have hnat := α.hom.naturality ((Opens.map f).map i.unop).op
                have hF : F.obj.map i ≫ F.obj.map (homOfLE (functor_obj_map_obj_le hf U₂.unop)).op =
                    F.obj.map (homOfLE (functor_obj_map_obj_le hf U₁.unop)).op ≫
                      F.obj.map (hf.functor.map ((Opens.map f).map i.unop)).op :=
                  (F.obj.map_comp _ _).symm.trans
                    ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_comp _ _))
                exact (Category.assoc _ _ _).symm.trans
                  ((eq_whisker hF (α.hom.app (op ((Opens.map f).obj U₂.unop)))).trans
                    ((Category.assoc _ _ _).trans
                      ((whisker_eq (F.obj.map (homOfLE (functor_obj_map_obj_le hf U₁.unop)).op)
                        hnat).trans (Category.assoc _ _ _).symm))) }⟩
          invFun := fun β ↦ ⟨
            { app := fun W ↦ β.hom.app (op (hf.functor.obj W.unop)) ≫
                G.obj.map (eqToHom (Opens.map_functor_eq' f hf W.unop).symm).op
              naturality := fun W₁ W₂ i ↦ by
                have hnat := β.hom.naturality (hf.functor.map i.unop).op
                have hG : G.obj.map ((Opens.map f).map (hf.functor.map i.unop)).op ≫
                      G.obj.map (eqToHom (Opens.map_functor_eq' f hf W₂.unop).symm).op =
                    G.obj.map (eqToHom (Opens.map_functor_eq' f hf W₁.unop).symm).op ≫
                      G.obj.map i :=
                  (G.obj.map_comp _ _).symm.trans
                    ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_comp _ _))
                exact (Category.assoc _ _ _).symm.trans
                  ((eq_whisker hnat
                    (G.obj.map (eqToHom (Opens.map_functor_eq' f hf W₂.unop).symm).op)).trans
                    ((Category.assoc _ _ _).trans
                      ((whisker_eq (β.hom.app (op (hf.functor.obj W₁.unop))) hG).trans
                        (Category.assoc _ _ _).symm))) }⟩
          left_inv := fun α ↦ by
            refine Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ?_))
            have hnat := α.hom.naturality (eqToHom (Opens.map_functor_eq' f hf W.unop).symm).op
            have hF : F.obj.map (homOfLE (functor_obj_map_obj_le hf (hf.functor.obj W.unop))).op ≫
                F.obj.map (hf.functor.map
                  (eqToHom (Opens.map_functor_eq' f hf W.unop).symm)).op = 𝟙 _ :=
              (F.obj.map_comp _ _).symm.trans
                ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_id _))
            exact (Category.assoc _ _ _).trans
              ((whisker_eq (F.obj.map
                (homOfLE (functor_obj_map_obj_le hf (hf.functor.obj W.unop))).op) hnat.symm).trans
                ((Category.assoc _ _ _).symm.trans
                  ((eq_whisker hF (α.hom.app W)).trans (Category.id_comp _))))
          right_inv := fun β ↦ by
            refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
            have hnat := β.hom.naturality (homOfLE (functor_obj_map_obj_le hf U.unop)).op
            have hG : G.obj.map ((Opens.map f).map
                  (homOfLE (functor_obj_map_obj_le hf U.unop))).op ≫
                G.obj.map (eqToHom
                  (Opens.map_functor_eq' f hf ((Opens.map f).obj U.unop)).symm).op = 𝟙 _ :=
              (G.obj.map_comp _ _).symm.trans
                ((congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_id _))
            exact (Category.assoc _ _ _).symm.trans
              ((eq_whisker hnat (G.obj.map (eqToHom
                (Opens.map_functor_eq' f hf ((Opens.map f).obj U.unop)).symm).op)).trans
                ((Category.assoc _ _ _).trans
                  ((whisker_eq (β.hom.app U) hG).trans (Category.comp_id _)))) }
      homEquiv_naturality_left_symm := fun _ _ ↦
        Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ Category.assoc _ _ _))
      homEquiv_naturality_right := fun _ _ ↦
        Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).symm)) }

lemma openEmbedding_sheafPullback_preservesInjectiveObjects {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsOpenEmbedding f) :
    ((Opens.map f).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).PreservesInjectiveObjects := by
  let V : Opens Y := ⟨Set.range f, hf.isOpen_range⟩
  let pb := (Opens.map f).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let pf := hf.functor.sheafPushforwardContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  have eIso : pb ≅ pf :=
    ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).leftAdjointUniq
      (openEmbeddingPushforwardAdj hf)
  have hover :
      ((Opens.grothendieckTopology Y).overPullback AddCommGrpCat.{0} V).PreservesInjectiveObjects := by
    have eV : (Opens.grothendieckTopology Y).overPullback AddCommGrpCat.{0} V ≅
        V.sheafRestrict (C := AddCommGrpCat.{0}) ⋙
          (V.overEquivalence.sheafCongr
            ((Opens.grothendieckTopology Y).over V)
            (Opens.grothendieckTopology V) AddCommGrpCat.{0}).inverse :=
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ (V.overEquivalence.sheafCongr
          ((Opens.grothendieckTopology Y).over V)
          (Opens.grothendieckTopology V) AddCommGrpCat.{0}).unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight V.overPullbackSheafEquivOver _
    have hsr : (V.sheafRestrict (C := AddCommGrpCat.{0})).PreservesInjectiveObjects :=
      V.sheafRestrict_preservesInjectiveObjects
    exact ⟨fun {I} hI ↦
      Injective.of_iso (eV.app I).symm
        ((Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
          (V.overEquivalence.sheafCongr _ _ AddCommGrpCat.{0}).toAdjunction).injective_obj
          (hsr.injective_obj hI))⟩
  have hpf : pf.PreservesInjectiveObjects := by
    have eF := hf.overPullbackSheafCongrIso AddCommGrpCat.{0}
    exact ⟨fun {I} hI ↦
      Injective.of_iso (eF.app I)
        ((Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
          (hf.overEquivalence.sheafCongr _ _ AddCommGrpCat.{0}).symm.toAdjunction).injective_obj
          (hover.injective_obj hI))⟩
  exact ⟨fun {I} hI ↦ Injective.of_iso (eIso.app I).symm (hpf.injective_obj hI)⟩

end OpenEmbeddingInjectives

section OpenEmbeddingLeray

theorem openEmbedding_cechPullback_leray {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsOpenEmbedding f) {ι : Type} (U : ι → Opens Y) (hUcov : ⨆ i, U i = ⊤) (n : ℕ) :
    let pb := (Opens.map f).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
    let U' : ι → Opens X := fun i ↦ (Opens.map f).obj (U i)
    have hU'cov : ⨆ i, U' i = ⊤ := iSup_opensMap_eq_top f U hUcov
    ∀ (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
      (hF : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U)))
      (hF' : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton ((pb.obj F).H' (k + 1) (s.inf U'))),
      HomologicalComplex.homologyMap
          (f.cechComplexPullback U
            (((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{0}
              (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app F).hom) n ≫
          (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov (pb.obj F) hF' n).hom =
        (TauCeti.Topology.homologyCechComplexIsoH U hUcov F hF n).hom ≫
          AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.pullback pb
            ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{0} _ _ _).inv F n) := by
  intro pb U' hU'cov
  have : pb.PreservesInjectiveObjects := openEmbedding_sheafPullback_preservesInjectiveObjects hf
  have hCovY : (Opens.grothendieckTopology Y).CoversTop U := (Opens.coversTop_iff Y U).2 hUcov
  have hCovX : (Opens.grothendieckTopology X).CoversTop U' := (Opens.coversTop_iff X U').2 hU'cov
  have hProd : ∀ {Z : TopCat.{0}} (V : ι → Opens Z)
      (G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}),
      (∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (G.H' (k + 1) (s.inf V))) →
      ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
        Subsingleton (G.H' (k + 1) (∏ᶜ fun j ↦ V (a j))) := fun V G hG m a k ↦
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Subsingleton (G.H' (k + 1) W)) V (fun s hs ↦ hG s hs k) a
  induction n with
  | zero =>
    intro F hF hF'
    rw [TauCeti.Topology.homologyCechComplexIsoH_zero, TauCeti.Topology.homologyCechComplexIsoH_zero,
      TauCeti.Topology.homologyZeroCechIso_def, TauCeti.Topology.homologyZeroCechIso_def]
    have := quasiIsoAt_cechAugmentation_zero_of_coversTop U isTerminalTop hCovY F
    let uF := (((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{0}
              (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app F).hom
    have haug := f.cechAugmentation_comp_cechComplexPullback U uF
    have h1 : HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop F.obj) 0 ≫
          HomologicalComplex.homologyMap (f.cechComplexPullback U uF) 0 =
        HomologicalComplex.homologyMap
            ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℕ) 0).map
              (uF.app (op ⊤))) 0 ≫
          HomologicalComplex.homologyMap (cechAugmentation U' isTerminalTop (pb.obj F).obj) 0 :=
      (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
        ((congrArg (fun φ ↦ HomologicalComplex.homologyMap φ 0) haug).trans
          (HomologicalComplex.homologyMap_comp _ _ _))
    rw [← cancel_epi (HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop F.obj) 0)]
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans
      ((Category.assoc _ _ _).trans ?_))
    have e1 := homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom U' isTerminalTop hCovX
      (pb.obj F)
    have e2 := homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom U isTerminalTop hCovY F
    refine (whisker_eq _ e1).trans
      (Eq.trans ?_ ((eq_whisker e2 _).trans (Category.assoc _ _ _)).symm)
    have e3 := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
      (c := ComplexShape.up ℕ) (j := 0) (f := uF.app (op ⊤))
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker e3 _).trans
      ((Category.assoc _ _ _).trans ?_))
    congr 1; ext x
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, AddEquiv.toAddCommGrpIso_hom]
    apply (CategoryTheory.Sheaf.H.equiv₀ (pb.obj F) isTerminalTop).injective
    refine ((CategoryTheory.Sheaf.H.equiv₀ (pb.obj F) isTerminalTop).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback
      (Opens.map f) isTerminalTop isTerminalTop F
      ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm x)).symm
    exact congrArg _ ((CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).apply_symm_apply x).symm
  | succ n ih =>
    intro F hF hF'
    let I := Injective.under F
    let Q := cokernel (Injective.ι F)
    have hQ : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (Q.H' (k + 1) (s.inf U)) :=
      fun s hs k ↦ CategoryTheory.Sheaf.H'.subsingleton_X₃
        (injectiveCokernelSequence_shortExact F) _ (k + 1)
        (Abelian.Ext.subsingleton_of_injective _ _ _) (hF s hs (k + 1))
    have hpbI : Injective (pb.obj I) := Functor.PreservesInjectiveObjects.injective_obj inferInstance
    have : Injective ((injectiveCokernelSequence F).map pb).X₂ := hpbI
    have hSpb : ((injectiveCokernelSequence F).map pb).ShortExact :=
      (injectiveCokernelSequence_shortExact F).map_of_exact pb
    have hQ' : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton ((pb.obj Q).H' (k + 1) (s.inf U')) :=
      fun s hs k ↦ CategoryTheory.Sheaf.H'.subsingleton_X₃ hSpb _ (k + 1)
        (Abelian.Ext.subsingleton_of_injective _ _ _) (hF' s hs (k + 1))
    let G := pb.obj F
    let Q_G := cokernel (Injective.ι G)
    have hQ_G : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (Q_G.H' (k + 1) (s.inf U')) :=
      fun s hs k ↦ CategoryTheory.Sheaf.H'.subsingleton_X₃
        (injectiveCokernelSequence_shortExact G) _ (k + 1)
        (Abelian.Ext.subsingleton_of_injective _ _ _) (hF' s hs (k + 1))
    have hSF : (cechInjectiveCokernelSequence U F).ShortExact :=
      cechInjectiveCokernelSequence_shortExact U fun m a ↦ hProd U F hF m a 0
    have hSG : (cechInjectiveCokernelSequence U' G).ShortExact :=
      cechInjectiveCokernelSequence_shortExact U' fun m a ↦ hProd U' G hF' m a 0
    have hI0 : IsZero (((cechComplexFunctor U).obj I.obj).homology (n + 1)) :=
      (exactAt_cechComplexFunctor_obj_obj_of_injective U I n).isZero_homology
    have : Epi (hSF.δ n (n + 1) rfl) := hSF.epi_δ n (n + 1) rfl hI0
    rw [← cancel_epi (hSF.δ n (n + 1) rfl)]
    let Φ := hSpb.homOfInjective (T := injectiveCokernelSequence G) (𝟙 G)
    let γ : pb.obj Q ⟶ Q_G := Φ.τ₃
    let adj := (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
    let Ψ : cechInjectiveCokernelSequence U F ⟶ cechInjectiveCokernelSequence U' G :=
      { τ₁ := f.cechComplexPullback U (adj.unit.app F).hom
        τ₂ := f.cechComplexPullback U (adj.unit.app I).hom ≫
          (cechComplexFunctor U').map Φ.τ₂.hom
        τ₃ := f.cechComplexPullback U (adj.unit.app Q).hom ≫
          (cechComplexFunctor U').map γ.hom
        comm₁₂ := by
          have h1 := f.cechComplexPullback_naturality U
            (adj.unit.app F).hom (adj.unit.app I).hom (Injective.ι F).hom
            (pb.map (Injective.ι F)).hom
            (Sheaf.hom_ext_iff.mp (adj.unit.naturality (Injective.ι F)))
          have h2 : (cechComplexFunctor U').map (pb.map (Injective.ι F)).hom ≫
              (cechComplexFunctor U').map Φ.τ₂.hom =
              (cechComplexFunctor U').map (Injective.ι G).hom := by
            have hc : pb.map (Injective.ι F) ≫ Φ.τ₂ = Injective.ι G := by
              refine Φ.comm₁₂.symm.trans ?_
              change (hSpb.homOfInjective (T := injectiveCokernelSequence G) (𝟙 G)).τ₁ ≫ _ = _
              rw [ShortComplex.ShortExact.homOfInjective_τ₁]
              exact Category.id_comp _
            exact ((cechComplexFunctor U').map_comp _ _).symm.trans
              (congrArg (cechComplexFunctor U').map (Sheaf.hom_ext_iff.mp hc))
          exact ((Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans
            ((Category.assoc _ _ _).trans (whisker_eq _ h2)))).symm
        comm₂₃ := by
          have h1 := f.cechComplexPullback_naturality U
            (adj.unit.app I).hom (adj.unit.app Q).hom (cokernel.π (Injective.ι F)).hom
            (pb.map (cokernel.π (Injective.ι F))).hom
            (Sheaf.hom_ext_iff.mp (adj.unit.naturality (cokernel.π (Injective.ι F))))
          have h2 : (cechComplexFunctor U').map (pb.map (cokernel.π (Injective.ι F))).hom ≫
              (cechComplexFunctor U').map γ.hom =
              (cechComplexFunctor U').map Φ.τ₂.hom ≫
              (cechComplexFunctor U').map (cokernel.π (Injective.ι G)).hom := by
            exact ((cechComplexFunctor U').map_comp _ _).symm.trans
              ((congrArg (cechComplexFunctor U').map (Sheaf.hom_ext_iff.mp Φ.comm₂₃.symm)).trans
                ((cechComplexFunctor U').map_comp _ _))
          exact ((Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans
            ((Category.assoc _ _ _).trans
              ((whisker_eq _ h2).trans (Category.assoc _ _ _).symm)))).symm }
    have hδC := HomologicalComplex.HomologySequence.δ_naturality Ψ hSF hSG n (n + 1) rfl
    let c := ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
      (AddCommGrpCat.of (ULift.{0} ℤ))).inv
    have hδH : AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.pullback pb c Q n) ≫
        AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map γ n) ≫
        AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ
          (injectiveCokernelSequence_shortExact G) n (n + 1) rfl) =
      AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ
          (injectiveCokernelSequence_shortExact F) n (n + 1) rfl) ≫
        AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.pullback pb c F (n + 1)) := by
      ext x
      simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
        Function.comp_apply]
      rw [CategoryTheory.Sheaf.H.pullback_δ pb c (injectiveCokernelSequence_shortExact F) n (n + 1) rfl x]
      have h := CategoryTheory.Sheaf.H.δ_naturality n (n + 1) rfl hSpb
        (injectiveCokernelSequence_shortExact G) Φ (CategoryTheory.Sheaf.H.pullback pb c Q n x)
      rw [ShortComplex.ShortExact.homOfInjective_τ₁] at h
      erw [CategoryTheory.Sheaf.H.map_id_apply] at h
      exact h
    have hLeray_F := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom U hUcov F hF hQ hSF n
    have hLeray_G := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom U' hU'cov G hF' hQ_G hSG n
    have hnat_γ := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom U' hU'cov hQ' hQ_G γ n
    have hIH := ih Q hQ hQ'
    dsimp only [Ψ] at hδC
    rw [HomologicalComplex.homologyMap_comp] at hδC
    calc hSF.δ n (n + 1) rfl ≫
            HomologicalComplex.homologyMap (f.cechComplexPullback U (adj.unit.app F).hom) (n + 1) ≫
            (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov G hF' (n + 1)).hom
        = (HomologicalComplex.homologyMap (f.cechComplexPullback U (adj.unit.app Q).hom) n ≫
            HomologicalComplex.homologyMap ((cechComplexFunctor U').map γ.hom) n) ≫
            hSG.δ n (n + 1) rfl ≫
            (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov G hF' (n + 1)).hom := by
          rw [← Category.assoc, hδC, Category.assoc]
      _ = HomologicalComplex.homologyMap (f.cechComplexPullback U (adj.unit.app Q).hom) n ≫
            (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov (pb.obj Q) hQ' n).hom ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map γ n) ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ
              (injectiveCokernelSequence_shortExact G) n (n + 1) rfl) := by
          rw [hLeray_G, Category.assoc, reassoc_of% hnat_γ]
      _ = (TauCeti.Topology.homologyCechComplexIsoH U hUcov Q hQ n).hom ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ
              (injectiveCokernelSequence_shortExact F) n (n + 1) rfl) ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.pullback pb c F (n + 1)) := by
          rw [reassoc_of% hIH, hδH]
      _ = hSF.δ n (n + 1) rfl ≫
            (TauCeti.Topology.homologyCechComplexIsoH U hUcov F hF (n + 1)).hom ≫
            AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.pullback pb c F (n + 1)) := by
          rw [reassoc_of% hLeray_F]

end OpenEmbeddingLeray

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
