module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.NumberTheory.SemistableReduction.NeronHensel
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.FrobScalarTorus
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Abelian-Variety Frobenius Kernel Finiteness Helper for `FrobScalarTorusProp`

Shows that a nonzero `q^2`-eigenvector of `Frob^2` on `T_ℓ(B(Kbar))` for an abelian variety `B / k`
satisfying `MulByDegree k B` yields a contradiction, by showing the reduced identity component of
`ker(Frob_B^2 - [q^2])` is an abelian variety of dimension `0`, forcing `(ker(Frob_B^2 - [q^2]))_red(Kbar)`
to be finite.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

private lemma qPowerFrobenius_eq_scheme {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (a : ℕ) (ha : Nat.card k = p ^ a) (C : CommGrp (Over (Spec (CommRingCat.of k)))) :
    Lib.NumberTheory.SemistableReduction.qPowerFrobeniusCommGrpHom k a ha C =
      Scheme.qPowerFrobeniusCommGrpHom k a ha C := by
  apply CommGrp.hom_ext; apply Over.OverMorphism.ext
  rw [Lib.NumberTheory.SemistableReduction.qPowerFrobeniusCommGrpHom_hom_hom_hom,
    Scheme.qPowerFrobeniusCommGrpHom_hom_hom_hom, Scheme.qPowerFrobeniusOver_left]
  rfl

private lemma postcomp_nsmul_id {S : Scheme} (Z : Over S) (C : CommGrp (Over S)) (m : ℕ)
    (x : Additive (Z ⟶ C.X)) :
    Additive.ofMul (Additive.toMul x ≫ (((m : ℤ) : End C).asHom.hom.hom.hom)) = m • x := by
  rw [show ((m : ℤ) : End C) = m • (1 : End C) by simp]
  induction m with
  | zero => simp [Hom.one_def, CommGrp.zero_hom_hom_hom]
  | succ m ih =>
    rw [succ_nsmul, End.add_asHom, CommGrp.add_hom_hom_hom, MonObj.comp_mul]
    exact (congrArg (· + x) ih).trans (succ_nsmul x m).symm

private lemma isCommMonObj_of_mono {S : Scheme} {X Y : Over S} [GrpObj X] [GrpObj Y]
    [IsCommMonObj Y] (f : X ⟶ Y) [Mono f] [IsMonHom f] : IsCommMonObj X := by
  rw [isCommMonObj_iff_isMulCommutative]
  refine fun Z ↦ ⟨⟨fun u v ↦ (cancel_mono f).mp ?_⟩⟩
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact mul_comm _ _

private lemma finite_kbar_points_of_trivial_idComp {k : Type} [Field k]
    (H : Grp (Over (Spec (.of k)))) [IsCommMonObj H.X]
    [LocallyOfFiniteType H.X.hom] [IsSeparated H.X.hom] [QuasiCompact H.X.hom]
    (H₀ : Over (Spec (.of k))) [GrpObj H₀] [IsCommMonObj H₀]
    [Smooth H₀.hom] [GeometricallyConnected H₀.hom] [IsIso H₀.hom]
    (j₀ : H₀ ⟶ H.X) [IsOpenImmersion j₀.left] [IsMonHom j₀] (hj_closed : IsClosed (Set.range j₀.left))
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar] :
    Finite (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ H.X)) := by
  let sK := Spec.algebraMap k Kbar
  let HK := (Over.pullback sK).obj H.X
  let : GrpObj HK := Functor.grpObjObj (F := Over.pullback sK) (G := H.X)
  let H₀K := (Over.pullback sK).obj H₀
  let : GrpObj H₀K := Functor.grpObjObj (F := Over.pullback sK) (G := H₀)
  let j₀K : H₀K ⟶ HK := (Over.pullback sK).map j₀
  have hjK_mon : IsMonHom j₀K :=
    ⟨IsMonHom.one_hom ((Over.pullback sK).mapGrp.map (Grp.homMk (A := Grp.mk H₀) (B := H) j₀)).hom.hom,
     IsMonHom.mul_hom ((Over.pullback sK).mapGrp.map (Grp.homMk (A := Grp.mk H₀) (B := H) j₀)).hom.hom⟩
  have hjK_open : IsOpenImmersion j₀K.left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left sK j₀).flip inferInstance
  have hjK_closed : IsClosed (Set.range j₀K.left) := by
    change IsClosed (Set.range ((Over.pullback sK).map j₀).left)
    rw [Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left sK j₀)]
    exact hj_closed.preimage (pullback.fst H.X.hom sK).continuous
  have : ConnectedSpace H₀K.left :=
    GeometricallyConnected.geometrically_connectedSpace sK _ _ (IsPullback.of_hasPullback H₀.hom sK)
  have : LocallyOfFiniteType HK.hom := by dsimp [HK]; infer_instance
  have : QuasiCompact HK.hom := by dsimp [HK]; infer_instance
  have : IsNoetherian HK.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType HK.hom
  have : Finite (_root_.ConnectedComponents HK.left) := TauCeti.finite_connectedComponents_of_noetherianSpace
  let e1 : (Over.map sK).obj (𝟙_ (Over (Spec (.of Kbar)))) ≅ Over.mk sK :=
    Over.isoMk (.refl _) (by simp [Over.tensorUnit_hom])
  let e1Mul : (Over.mk sK ⟶ H.X) ≃* ((Over.map sK).obj (𝟙_ (Over (Spec (.of Kbar)))) ⟶ H.X) :=
    { toFun := fun p ↦ e1.hom ≫ p, invFun := fun p ↦ e1.inv ≫ p,
      left_inv := fun p ↦ Iso.inv_hom_id_assoc e1 p, right_inv := fun p ↦ Iso.hom_inv_id_assoc e1 p,
      map_mul' := fun p₁ p₂ ↦ by
        simp only [Hom.mul_def, ← Category.assoc]
        exact congrArg (· ≫ μ[H.X]) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) }
  let eA := (TauCeti.GroupScheme.baseChangePointMulEquiv sK H (𝟙_ (Over (Spec (.of Kbar))))).symm
  let toSectionAdd : Additive (Over.mk sK ⟶ H.X) ≃+ Additive (𝟙_ (Over (Spec (.of Kbar))) ⟶ HK) :=
    MulEquiv.toAdditive (e1Mul.trans eA)
  let cp : (𝟙_ (Over (Spec (.of Kbar)))).left := IsLocalRing.closedPoint Kbar
  let cls : Additive (Over.mk sK ⟶ H.X) → _root_.ConnectedComponents HK.left :=
    fun p ↦ ConnectedComponents.mk ((Additive.toMul (toSectionAdd p)).left cp)
  have hcls_inj : Function.Injective cls := fun p₁ p₂ h ↦ by
    let q : 𝟙_ (Over (Spec (.of Kbar))) ⟶ HK := Additive.toMul (toSectionAdd p₂)
    let p : 𝟙_ (Over (Spec (.of Kbar))) ⟶ HK := Additive.toMul (toSectionAdd p₁)
    have hconn : q.left cp ∈ connectedComponent (p.left cp) :=
      (ConnectedComponents.coe_eq_coe.mp h.symm).subset mem_connectedComponent
    let f := (TauCeti.leftTranslation q⁻¹).hom
    have h1 : toUnit (𝟙_ (Over (Spec (.of Kbar)))) = 𝟙 _ := toUnit_unique _ _
    have hfq : q ≫ f = η[HK] := by
      rw [TauCeti.comp_leftTranslation_hom, h1, Category.id_comp, inv_mul_cancel, Hom.one_def,
        h1, Category.id_comp]
    have hfp : p ≫ f = Additive.toMul (toSectionAdd (-p₂ + p₁)) := by
      rw [TauCeti.comp_leftTranslation_hom, h1, Category.id_comp]
      change q⁻¹ * p = Additive.toMul (toSectionAdd (-p₂ + p₁))
      rw [map_add, map_neg]; rfl
    have hmem_conn : (Additive.toMul (toSectionAdd (-p₂ + p₁))).left cp ∈
        connectedComponent (η[HK].left cp) := by
      rw [← show f.left (p.left cp) = (Additive.toMul (toSectionAdd (-p₂ + p₁))).left cp from by
            rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hfp],
          ← show f.left (q.left cp) = η[HK].left cp from by
            rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hfq]]
      exact (isConnected_connectedComponent.image f.left f.left.continuous.continuousOn).subset_connectedComponent
        ⟨q.left cp, hconn, rfl⟩ ⟨p.left cp, mem_connectedComponent, rfl⟩
    have hrange_clopen : IsClopen (Set.range j₀K.left) :=
      ⟨hjK_closed, j₀K.left.isOpenEmbedding.isOpen_range⟩
    have hη_mem : η[HK].left cp ∈ Set.range j₀K.left :=
      ⟨η[H₀K].left cp, by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hjK_mon.one_hom]⟩
    have hsub_conn : connectedComponent (η[HK].left cp) ⊆ Set.range j₀K.left := fun y hy ↦ by
      by_contra hy_not
      obtain ⟨z, _, hz1, hz2⟩ := isConnected_connectedComponent.isPreconnected
        (Set.range j₀K.left) (Set.range j₀K.left)ᶜ hrange_clopen.isOpen
        hrange_clopen.isClosed.isOpen_compl (fun _ _ ↦ em _)
        ⟨η[HK].left cp, mem_connectedComponent, hη_mem⟩ ⟨y, hy, hy_not⟩
      exact hz2 hz1
    have : Subsingleton (𝟙_ (Over (Spec (.of Kbar)))).left :=
      inferInstanceAs (Subsingleton (Spec (.of Kbar)))
    have hr_range : Set.range (Additive.toMul (toSectionAdd (-p₂ + p₁))).left ⊆ Set.range j₀K.left := by
      rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w cp]; exact hsub_conn hmem_conn
    let lK : 𝟙_ (Over (Spec (.of Kbar))) ⟶ H₀K :=
      Over.homMk (IsOpenImmersion.lift j₀K.left _ hr_range)
        (by rw [← Over.w j₀K, ← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w _)
    have hlK_eq : lK = toUnit _ ≫ η[H₀K] := by
      have : IsIso H₀K.hom := by dsimp [H₀K]; infer_instance
      apply Over.OverMorphism.ext; apply (cancel_mono H₀K.hom).mp
      exact (Over.w lK).trans (Over.w (toUnit _ ≫ η[H₀K])).symm
    have hlKj : lK ≫ j₀K = Additive.toMul (toSectionAdd (-p₂ + p₁)) :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hzero : toSectionAdd (-p₂ + p₁) = 0 := by
      apply Additive.toMul.injective
      change Additive.toMul (toSectionAdd (-p₂ + p₁)) = 1
      rw [← hlKj, hlK_eq, Category.assoc, hjK_mon.one_hom]; rfl
    have hneg : -p₂ + p₁ = 0 := toSectionAdd.injective (by simpa using hzero)
    exact (neg_add_eq_zero.mp hneg).symm
  exact Finite.of_injective cls hcls_inj

private lemma finite_kbar_points_of_kernel_frob
    {k : Type} [Field k] [Finite k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (a : ℕ) (ha : Nat.card k = p ^ a)
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (hMul : ∀ B' : TauCeti.AlgebraicGeometry.AbelianVariety k, Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B')
    (H : Grp (Over (Spec (.of k)))) [IsCommMonObj H.X] [IsProper H.X.hom] [Smooth H.X.hom]
    (iH : H ⟶ Grp.mk B.toOver) [Mono iH.hom.hom]
    (hiH_kill : iH.hom.hom ≫ (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)) ^ 2 -
      (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver))).asHom.hom.hom.hom = 1)
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar] :
    Finite (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ H.X)) := by
  have : LocallyOfFiniteType H.X.hom := inferInstance
  have : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  let cp : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  let U₀ := H.X.left.connectedComponentOpen (η[H.X].left cp)
  let H₀ : Over (Spec (.of k)) := Over.mk (U₀.ι ≫ H.X.hom)
  let j₀ : H₀ ⟶ H.X := Over.homMk U₀.ι rfl
  have hj₀_open : IsOpenImmersion j₀.left := inferInstanceAs (IsOpenImmersion U₀.ι)
  have hj₀_closed_imm : IsClosedImmersion j₀.left := inferInstanceAs (IsClosedImmersion U₀.ι)
  have hj₀_closed : IsClosed (Set.range j₀.left) := hj₀_closed_imm.isClosedEmbedding.isClosed_range
  have : Mono j₀ := Over.mono_of_mono_left j₀
  have : Smooth H₀.hom := inferInstanceAs (Smooth (U₀.ι ≫ H.X.hom))
  have : ConnectedSpace H₀.left := Scheme.connectedSpace_connectedComponentOpen H.X.left _
  have hrange_one : Set.range η[H.X].left ⊆ Set.range j₀.left := by
    rintro _ ⟨y, rfl⟩
    have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    rw [Subsingleton.elim y cp]
    exact ⟨⟨η[H.X].left cp, by dsimp [U₀]; rw [← SetLike.mem_coe, Scheme.coe_connectedComponentOpen]; exact mem_connectedComponent⟩, rfl⟩
  let sec₀ : 𝟙_ (Over (Spec (.of k))) ⟶ H₀ :=
    Over.homMk (IsOpenImmersion.lift j₀.left η[H.X].left hrange_one)
      (by rw [← Over.w j₀, ← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w _)
  have : GeometricallyConnected H₀.hom :=
    TauCeti.geometricallyConnected_of_section (s := sec₀.left) (by simp [Over.tensorUnit_hom])
  have : ConnectedSpace (H₀ ⊗ H₀).left := by
    change ConnectedSpace ↥(pullback H₀.hom H₀.hom); infer_instance
  have hrange_mul : Set.range ((j₀ ⊗ₘ j₀) ≫ μ[H.X]).left ⊆ Set.range j₀.left := by
    rw [show Set.range j₀.left = (U₀ : Set H.X.left) from Scheme.Opens.range_ι U₀]
    dsimp only [U₀]; rw [Scheme.coe_connectedComponentOpen]
    rintro _ ⟨p, rfl⟩
    let pt0 : (H₀ ⊗ H₀).left := (lift sec₀ sec₀).left cp
    have hpt0 : ((j₀ ⊗ₘ j₀) ≫ μ[H.X]).left pt0 = η[H.X].left cp := by
      have h1 : lift sec₀ sec₀ ≫ (j₀ ⊗ₘ j₀) = lift η[H.X] η[H.X] := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst,
            show sec₀ ≫ j₀ = η[H.X] from Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)]
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd,
            show sec₀ ≫ j₀ = η[H.X] from Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)]
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Category.assoc, h1]
      have h_id1 : (1 : 𝟙_ (Over (Spec (.of k))) ⟶ H.X) = η[H.X] := by
        rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
      change (lift η[H.X] η[H.X] ≫ μ[H.X]).left cp = _
      rw [← h_id1, show lift (1 : _ ⟶ H.X) 1 ≫ μ[H.X] = 1 * 1 from rfl, _root_.mul_one, h_id1]
    rw [← hpt0]
    exact (isConnected_univ.image ((j₀ ⊗ₘ j₀) ≫ μ[H.X]).left
      ((j₀ ⊗ₘ j₀) ≫ μ[H.X]).left.continuous.continuousOn).isPreconnected.subset_connectedComponent
      ⟨pt0, Set.mem_univ _, rfl⟩ ⟨p, Set.mem_univ _, rfl⟩
  have hrange_inv : Set.range (j₀ ≫ ι[H.X]).left ⊆ Set.range j₀.left := by
    rw [show Set.range j₀.left = (U₀ : Set H.X.left) from Scheme.Opens.range_ι U₀]
    dsimp only [U₀]; rw [Scheme.coe_connectedComponentOpen]
    rintro _ ⟨p, rfl⟩
    let pt0 : H₀.left := sec₀.left cp
    have hpt0 : (j₀ ≫ ι[H.X]).left pt0 = η[H.X].left cp := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Category.assoc,
        show sec₀ ≫ j₀ = η[H.X] from Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _), GrpObj.one_inv]
    rw [← hpt0]
    exact (isConnected_univ.image (j₀ ≫ ι[H.X]).left (j₀ ≫ ι[H.X]).left.continuous.continuousOn).isPreconnected.subset_connectedComponent
      ⟨pt0, Set.mem_univ _, rfl⟩ ⟨p, Set.mem_univ _, rfl⟩
  let grp₀ : GrpObj H₀ := TauCeti.grpObjOfMono j₀ sec₀
    (Over.homMk (IsOpenImmersion.lift j₀.left _ hrange_mul) (by rw [← Over.w j₀, ← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w _))
    (Over.homMk (IsOpenImmersion.lift j₀.left _ hrange_inv) (by rw [← Over.w j₀, ← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w _))
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)) (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))
  have hj₀_mon : letI := grp₀; IsMonHom j₀ := TauCeti.isMonHom_grpObjOfMono j₀ _ _ _ _ _ _
  have : IsProper H₀.hom := by change IsProper (j₀.left ≫ H.X.hom); exact MorphismProperty.comp_mem @IsProper _ _ (inferInstance : IsProper j₀.left) inferInstance
  let B' : TauCeti.AlgebraicGeometry.AbelianVariety k :=
    { toOver := H₀, grpObj := grp₀, isProper := inferInstance, geometricallyIntegral := Smooth.geometricallyIntegral H₀.hom }
  have : IsCommMonObj B'.toOver := B'.isCommMonObj
  let j₀Grp : Grp.mk B'.toOver ⟶ H := letI := grp₀; have : IsMonHom j₀ := hj₀_mon; Grp.homMk (A := Grp.mk B'.toOver) (B := H) j₀
  let incl : CommGrp.mk B'.toOver ⟶ CommGrp.mk B.toOver := InducedCategory.homMk (j₀Grp ≫ iH)
  have hMono_incl : Mono incl.hom.hom.hom := by change Mono (j₀ ≫ iH.hom.hom); infer_instance
  let FrobB := Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)
  let φEnd : End (CommGrp.mk B.toOver) := (End.of FrobB) ^ 2 - (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver))
  have hFrobB' : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B'.toOver)) ^ 2).asHom =
      (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B'.toOver)).asHom := by
    have hkill : incl ≫ φEnd.asHom = 0 := by
      apply CommGrp.hom_ext; change (j₀ ≫ iH.hom.hom) ≫ φEnd.asHom.hom.hom.hom = 1; rw [Category.assoc, hiH_kill, comp_one]
    have hnat : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B'.toOver)) ^ 2).asHom ≫ incl = incl ≫ ((End.of FrobB) ^ 2).asHom := by
      simp only [pow_two, End.mul_asHom, Category.assoc]
      rw [Scheme.qPowerFrobeniusCommGrpHom_naturality, ← Category.assoc, Scheme.qPowerFrobeniusCommGrpHom_naturality, Category.assoc]
    have hint : (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B'.toOver)).asHom ≫ incl = incl ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom := by
      rw [End.intCast_asHom_comp]
    have hsub : incl ≫ ((End.of FrobB) ^ 2).asHom = incl ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom := by
      have hadd : incl ≫ φEnd.asHom + incl ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom = incl ≫ ((End.of FrobB) ^ 2).asHom := by
        rw [← Preadditive.comp_add, ← End.add_asHom, sub_add_cancel]
      rw [hkill, zero_add] at hadd; exact hadd.symm
    have hEq : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B'.toOver)) ^ 2).asHom ≫ incl =
        (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B'.toOver)).asHom ≫ incl := by rw [hnat, hsub, ← hint]
    exact CommGrp.hom_ext _ _ ((cancel_mono incl.hom.hom.hom).mp (congrArg (fun f : CommGrp.mk B'.toOver ⟶ CommGrp.mk B.toOver ↦ f.hom.hom.hom) hEq))
  have hdim0 : Module.finrank k B'.TangentSpace = 0 := abelianVariety_dim_eq_zero_of_frob_pow_eq_mulBy ha (by omega) B' (hMul B') hFrobB'
  have hB'dim : B'.dim = 0 := by rw [← AbelianVariety.finrank_tangentSpace_eq_dim B', hdim0]; rfl
  have : IsIso B'.toOver.hom := (AbelianVariety.isIso_toOver_hom_iff B').mpr hB'dim
  let _ := grp₀
  exact finite_kbar_points_of_trivial_idComp H H₀ j₀ hj₀_closed Kbar

lemma frob_pow_two_abelianVariety_tate_eq_zero
    {k : Type} [Field k] [Finite k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (a : ℕ) (ha : Nat.card k = p ^ a)
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (hMul : ∀ B' : TauCeti.AlgebraicGeometry.AbelianVariety k, Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B')
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (v : TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ B.toOver)))
    (hv_frob :
      let Frob := TauCeti.TateModule.mapLinearMap (p := ℓ)
        (Lib.NumberTheory.SemistableReduction.postcompAddHom (Over.mk (Spec.algebraMap k Kbar))
          (Lib.NumberTheory.SemistableReduction.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)))
      Frob (Frob v) = ((Nat.card k : ℤ_[ℓ]) ^ 2) • v) :
    v = 0 := by
  let FrobB := Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)
  let φEnd : End (CommGrp.mk B.toOver) :=
    (End.of FrobB) ^ 2 - (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver))
  let φGrp : Grp.mk B.toOver ⟶ Grp.mk B.toOver := φEnd.asHom.hom
  let K := Limits.kernel φGrp
  have : IsCommMonObj K.X := TauCeti.GroupScheme.isCommMonObj_kernel φGrp
  have : IsClosedImmersion (Limits.kernel.ι φGrp).hom.hom.left := by
    have : IsClosedImmersion η[B.toOver].left :=
      η[B.toOver].left.isClosedImmersion_of_comp_eq_id (by rw [← Over.tensorUnit_hom]; exact Over.w η[B.toOver])
    exact MorphismProperty.of_isPullback (TauCeti.GroupScheme.isPullback_kernel_left φGrp).flip inferInstance
  have : IsProper K.X.hom := by
    rw [← Over.w (Limits.kernel.ι φGrp).hom.hom]; exact MorphismProperty.comp_mem @IsProper _ _ inferInstance B.isProper
  let H := TauCeti.GroupScheme.reduced K
  have hmono_red : Mono (TauCeti.GroupScheme.reducedOverι K) := Over.mono_of_mono_left (TauCeti.GroupScheme.reducedOverι K)
  have : IsCommMonObj H.X := isCommMonObj_of_mono (X := TauCeti.GroupScheme.reducedOver K) (TauCeti.GroupScheme.reducedOverι K)
  have : IsProper H.X.hom := by
    change IsProper (TauCeti.GroupScheme.reducedOver K).hom
    rw [← Over.w (TauCeti.GroupScheme.reducedOverι K)]
    exact MorphismProperty.comp_mem @IsProper _ _ (inferInstance : IsProper (TauCeti.GroupScheme.reducedOverι K).left) inferInstance
  have : Smooth H.X.hom := TauCeti.GroupScheme.smooth_reduced K
  let iH : H ⟶ Grp.mk B.toOver := TauCeti.GroupScheme.reducedι K ≫ Limits.kernel.ι φGrp
  have : Mono iH.hom.hom := by
    have : Mono (TauCeti.GroupScheme.reducedι K).hom.hom := by
      rw [TauCeti.GroupScheme.reducedι_hom_hom]; exact hmono_red
    exact mono_comp _ _
  have hiH_kill : iH.hom.hom ≫ φGrp.hom.hom = 1 := by
    change ((TauCeti.GroupScheme.reducedι K).hom.hom ≫ (Limits.kernel.ι φGrp).hom.hom) ≫ φGrp.hom.hom = 1
    rw [Category.assoc, TauCeti.GroupScheme.kernel_ι_comp_hom, comp_one]
  have : Finite (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ H.X)) :=
    finite_kbar_points_of_kernel_frob a ha B hMul H iH hiH_kill Kbar
  let M_card := Nat.card (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ H.X))
  have hM_pos : 0 < M_card := Nat.card_pos
  let c := M_card.factorization ℓ
  let b := M_card / ℓ ^ c
  have hM_eq : M_card = ℓ ^ c * b := (Nat.mul_div_cancel' (Nat.ordProj_dvd M_card ℓ)).symm
  have hcop : Nat.Coprime b ℓ := by
    have : ¬ ℓ ∣ b := fun hdvd ↦ by
      have h1 : ℓ ^ (c + 1) ∣ M_card := by
        rw [hM_eq, pow_succ]; obtain ⟨t, ht⟩ := hdvd; exact ⟨t, by rw [ht]; ring⟩
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization (Fact.out : ℓ.Prime) hM_pos.ne').mp h1
      omega
    exact ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr this).symm
  let sK := Spec.algebraMap k Kbar
  have h_kill (n : ℕ) : M_card • (TauCeti.TateModule.proj n v : Additive (Over.mk sK ⟶ B.toOver)) = 0 := by
    let x : Additive (Over.mk sK ⟶ B.toOver) := TauCeti.TateModule.proj n v
    have hfx : Additive.toMul x ≫ φGrp.hom.hom = 1 := by
      have hv2 := congrArg (fun z ↦ (TauCeti.TateModule.proj n z : Additive (Over.mk sK ⟶ B.toOver))) hv_frob
      have h_lhs : (TauCeti.TateModule.proj n (TauCeti.TateModule.mapLinearMap (p := ℓ)
          (Lib.NumberTheory.SemistableReduction.postcompAddHom (Over.mk sK)
            (Lib.NumberTheory.SemistableReduction.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)))
          (TauCeti.TateModule.mapLinearMap (p := ℓ)
            (Lib.NumberTheory.SemistableReduction.postcompAddHom (Over.mk sK)
              (Lib.NumberTheory.SemistableReduction.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver))) v)) :
            Additive (Over.mk sK ⟶ B.toOver)) = Additive.ofMul (Additive.toMul x ≫ (End.of FrobB ^ 2).asHom.hom.hom.hom) := by
        rw [qPowerFrobenius_eq_scheme]
        simp only [TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
        apply Additive.toMul.injective
        change (Additive.toMul x ≫ FrobB.hom.hom.hom) ≫ FrobB.hom.hom.hom = _
        rw [Category.assoc]; rfl
      have h_rhs : (TauCeti.TateModule.proj n (((Nat.card k : ℤ_[ℓ]) ^ 2) • v) : Additive (Over.mk sK ⟶ B.toOver)) =
          Additive.ofMul (Additive.toMul x ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom.hom.hom.hom) := by
        rw [← Nat.cast_pow, TauCeti.TateModule.proj_smul, map_natCast, Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), AddSubgroup.coe_nsmul]
        exact (postcomp_nsmul_id (Over.mk sK) (CommGrp.mk B.toOver) (Nat.card k ^ 2) x).symm
      rw [h_lhs, h_rhs] at hv2
      have hadd : Additive.ofMul (Additive.toMul x ≫ φGrp.hom.hom) +
          Additive.ofMul (Additive.toMul x ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom.hom.hom.hom) =
          Additive.ofMul (Additive.toMul x ≫ (End.of FrobB ^ 2).asHom.hom.hom.hom) := by
        apply Additive.toMul.injective
        change (Additive.toMul x ≫ φEnd.asHom.hom.hom.hom) *
          (Additive.toMul x ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom.hom.hom.hom) = _
        rw [← MonObj.comp_mul, ← CommGrp.add_hom_hom_hom, ← End.add_asHom, sub_add_cancel]; rfl
      exact Additive.ofMul.injective (by
        have hzero : Additive.ofMul (Additive.toMul x ≫ φGrp.hom.hom) = 0 := by
          rw [← add_sub_cancel_right (Additive.ofMul (Additive.toMul x ≫ φGrp.hom.hom))
            (Additive.ofMul (Additive.toMul x ≫ (((Nat.card k ^ 2 : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom.hom.hom.hom)),
            hadd.trans hv2, sub_self]
        exact hzero)
    let yK := TauCeti.GroupScheme.kernelLift (f := φGrp) (Additive.toMul x) hfx
    have : IsReduced (Over.mk sK).left := inferInstanceAs (IsReduced (Spec (.of Kbar)))
    have : IsThickening (TauCeti.GroupScheme.reducedι K).hom.hom.left := TauCeti.GroupScheme.isThickening_reducedι K
    let yH : Additive (Over.mk sK ⟶ H.X) := Additive.ofMul
      (closedImmersionOverLift (TauCeti.GroupScheme.reducedι K).hom.hom yK
        (IsThickening.ker_le_ker (TauCeti.GroupScheme.reducedι K).hom.hom.left yK.left))
    have hyH_card : M_card • yH = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (G := Additive (Over.mk sK ⟶ H.X)) yH)
    let πAdd : Additive (Over.mk sK ⟶ H.X) →+ Additive (Over.mk sK ⟶ B.toOver) :=
      { toFun := fun u ↦ Additive.ofMul (Additive.toMul u ≫ iH.hom.hom)
        map_zero' := Additive.toMul.injective (by simp [Hom.one_def, IsMonHom.one_hom])
        map_add' := fun _ _ ↦ Additive.toMul.injective (by simp [Hom.mul_def, IsMonHom.mul_hom]) }
    have hπ : πAdd yH = x := Additive.toMul.injective (by
      show closedImmersionOverLift (TauCeti.GroupScheme.reducedι K).hom.hom yK _ ≫
        (TauCeti.GroupScheme.reducedι K).hom.hom ≫ (Limits.kernel.ι φGrp).hom.hom = Additive.toMul x
      rw [← Category.assoc, closedImmersionOverLift_comp, TauCeti.GroupScheme.kernelLift_ι])
    have hkill_x : M_card • x = 0 := by rw [← hπ, ← map_nsmul, hyH_card, map_zero]
    exact hkill_x
  refine TauCeti.TateModule.ext fun n ↦ Subtype.ext ?_
  have hpow_proj : (ℓ ^ c) • (TauCeti.TateModule.proj (n + c) v : Additive (Over.mk sK ⟶ B.toOver)) =
      (TauCeti.TateModule.proj n v : Additive (Over.mk sK ⟶ B.toOver)) := by
    induction c with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, pow_succ, mul_smul]
      have hs : ℓ • (TauCeti.TateModule.proj (n + m.succ) v : Additive (Over.mk sK ⟶ B.toOver)) = TauCeti.TateModule.proj (n + m) v := by
        have hs0 := congrArg Subtype.val (TauCeti.TateModule.proj_succ v (n + m))
        rw [TauCeti.tateModuleTransition_apply] at hs0; exact hs0
      change ℓ ^ m • (ℓ • (TauCeti.TateModule.proj (n + m.succ) v : Additive (Over.mk sK ⟶ B.toOver))) = _
      rw [hs]; exact ih
  let z : Additive (Over.mk sK ⟶ B.toOver) := TauCeti.TateModule.proj n v
  have hbz : b • z = 0 := by
    rw [show z = (ℓ ^ c) • (TauCeti.TateModule.proj (n + c) v : Additive (Over.mk sK ⟶ B.toOver)) from hpow_proj.symm,
      ← mul_smul, mul_comm b (ℓ ^ c), ← hM_eq]; exact h_kill (n + c)
  have hlz : (ℓ ^ n) • z = 0 := by
    rw [show z = (ℓ ^ c) • (TauCeti.TateModule.proj (n + c) v : Additive (Over.mk sK ⟶ B.toOver)) from hpow_proj.symm,
      ← mul_smul, ← pow_add]; exact (AddSubgroup.torsionBy.nsmul_iff).mp (TauCeti.TateModule.proj (n + c) v).2
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr (hcop.pow_right n)
  rw [Nat.cast_pow] at huw
  have hz0 : z = (u * (b : ℤ) + w * ((ℓ : ℤ) ^ n)) • z := by rw [huw, one_zsmul]
  rw [map_zero, AddSubgroup.coe_zero]; change z = 0; rw [hz0, add_zsmul, mul_zsmul, mul_zsmul]; simp only [← natCast_zsmul] at hbz hlz
  rw [hbz, ← Nat.cast_pow, hlz, smul_zero, smul_zero, add_zero]
end Lib.HilbertModularForms.Geometry.Engine.Compactification
