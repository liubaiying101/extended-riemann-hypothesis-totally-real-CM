module

public import Lib.HilbertModularForms.Geometry.Engine.RMDualGenFiber
public import Lib.Shimura.Deformation.TangentBound
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.TrivSqZeroExt

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_artinian_local_factors (k R_art : Type)
    [Field k] [CommRing R_art] [Algebra k R_art] [FiniteDimensional k R_art] [Nontrivial R_art] :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → Type) (_ : ∀ α, CommRing (S α))
      (_ : ∀ α, Algebra k (S α)) (_ : ∀ α, IsLocalRing (S α))
      (_ : ∀ α, FiniteDimensional k (S α)) (e : R_art ≃ₐ[k] ∀ α, S α),
      ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] (f : R_art →ₐ[k] C),
        ∃ (α : ι) (g : S α →ₐ[k] C), f = g.comp ((Pi.evalAlgHom k S α).comp e.toAlgHom) := by
  classical
  have : IsArtinianRing R_art := IsArtinianRing.of_finite k R_art
  let : Fintype (MaximalSpectrum R_art) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_nilradical R_art
  have hN1 : nilradical R_art ^ (N + 1) = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans hN.le)
  let S : MaximalSpectrum R_art → Type := fun I ↦ R_art ⧸ I.asIdeal ^ (N + 1)
  have hloc (I : MaximalSpectrum R_art) : IsLocalRing (S I) := by
    have : Nontrivial (S I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top I.isMaximal.ne_top (Ideal.pow_le_self (Nat.succ_ne_zero N)))
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have u_nm {a : R_art} (ha : a ∉ I.asIdeal) :
        IsUnit (Ideal.Quotient.mk (I.asIdeal ^ (N + 1)) a) := by
      have htop : I.asIdeal ⊔ Ideal.span {a} = ⊤ := by_contra fun h ↦
        ha ((le_sup_right.trans (I.isMaximal.eq_of_le h le_sup_left).ge) (Ideal.subset_span rfl))
      obtain ⟨m, hm, s, hs, hms⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
      let u := Ideal.Quotient.mk (I.asIdeal ^ (N + 1)) m
      have hu : u ^ (N + 1) = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hm (N + 1)
      have h1u : IsUnit (1 - u) := IsUnit.of_mul_eq_one (∑ j ∈ Finset.range (N + 1), u ^ j) <| by
        have := geom_sum_mul_neg u (N + 1); rwa [hu, sub_zero, mul_comm] at this
      have hmul : Ideal.Quotient.mk (I.asIdeal ^ (N + 1)) c *
          Ideal.Quotient.mk (I.asIdeal ^ (N + 1)) a = 1 - u := by
        rw [← map_mul, eq_sub_iff_add_eq', ← map_add, mul_comm, hms, map_one]
      exact isUnit_of_mul_isUnit_right (hmul.symm ▸ h1u)
    by_cases hr : r ∈ I.asIdeal <;> [right; left]
    · exact u_nm fun h ↦ I.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem hr h))
    · exact u_nm hr
  have hfd (I : MaximalSpectrum R_art) : FiniteDimensional k (S I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k _).toLinearMap Ideal.Quotient.mk_surjective
  let e : R_art ≃ₐ[k] ∀ I, S I :=
    (((AlgEquiv.quotientBot R_art R_art).symm.trans (Ideal.quotientEquivAlgOfEq R_art hN1.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R_art (N + 1))).restrictScalars k
  refine ⟨MaximalSpectrum R_art, inferInstance, S, inferInstance, inferInstance, hloc, hfd, e,
    fun C _ _ _ f ↦ ?_⟩
  let idem (I : MaximalSpectrum R_art) : R_art := e.symm (Pi.single I 1)
  have hsum : ∑ I, f (idem I) = 1 := by
    rw [← map_sum, ← map_one f]; congr 1; apply e.injective; ext I; simp [idem]
  obtain ⟨α, -, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hsum one_ne_zero)
  have hα_idem : f (idem α) * (1 - f (idem α)) = 0 := by
    have hid : idem α * idem α = idem α :=
      e.injective (by ext I; by_cases h : I = α <;> [subst h; skip] <;> simp [idem, *])
    rw [mul_sub, mul_one, ← map_mul, hid, sub_self]
  have hα_one : f (idem α) = 1 := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (f (idem α)) with hu | hu
    · exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hα_idem)).symm
    · exact absurd (hu.mul_left_eq_zero.mp hα_idem) hα_ne
  let g : S α →ₐ[k] C :=
    { toFun s := f (e.symm (Pi.single α s)), map_one' := hα_one, map_zero' := by simp
      map_mul' s₁ s₂ := by rw [← map_mul, ← map_mul, Pi.single_mul]
      map_add' s₁ s₂ := by rw [← map_add, ← map_add, Pi.single_add]
      commutes' c := by
        have hs : Pi.single α (algebraMap k (S α) c) = c • Pi.single α (1 : S α) := by
          ext I; by_cases h : I = α <;> [subst h; skip] <;> simp [Algebra.algebraMap_eq_smul_one, *]
        rw [hs, map_smul, map_smul, hα_one, Algebra.algebraMap_eq_smul_one] }
  refine ⟨α, g, AlgHom.ext fun x ↦ ?_⟩
  have hx : e.symm (Pi.single α (e x α)) = idem α * x :=
    e.injective (by ext I; by_cases h : I = α <;> [subst h; skip] <;> simp [idem, *])
  simp [g, hx, hα_one]

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_point_lift {S : Scheme.{0}} (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A] {g : ℕ} (hA_sm : SmoothOfRelativeDimension g A.hom)
    {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ S}
    {M : Type} [AddCommGroup M] [Module k M]
    {τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ S}
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = x₀)
    {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : specOver k C ⟶ (Over.pullback x₀).obj A) :
    ∃ Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A,
      TangentBound.toSqZeroSpec C ≫ Y = (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv y := by
  have h_fib : SmoothOfRelativeDimension g ((Over.pullback τ).obj A).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) τ).isPullback hA_sm
  let y' := (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv y
  obtain ⟨V', z', hmem, hchart⟩ := exists_isEtaleChart (y'.left (IsLocalRing.closedPoint C)) h_fib
  obtain ⟨Y, ⟨hY_red, -⟩, -⟩ :=
    hchart (t := specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C)))
      y'.left (TrivSqZeroExt.inl ∘ _) (landsIn_iff_mem.mpr hmem)
      ((Over.w y').trans (TangentBound.toSqZeroSpec C).w.symm) rfl
  exact ⟨Y, Over.OverMorphism.ext hY_red⟩

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_sq_nat {S : Scheme.{0}} (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A] {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ S}
    {M : Type} [AddCommGroup M] [Module k M]
    {τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ S}
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = x₀)
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    (h : C →ₐ[k] C')
    {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
      (Over.pullback τ).obj A}
    {y : specOver k C ⟶ (Over.pullback x₀).obj A}
    (hZ : TangentBound.toSqZeroSpec C ≫ Z =
      (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv y) :
    TangentBound.toSqZeroSpec C' ≫ TangentBound.sqZeroSpecMap (M := M) h ≫ Z =
      (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv (specOver.map h ≫ y) := by
  let hbc := rmModuli2FiberMap_isGroupBaseChange A hred
  have h1 : TangentBound.toSqZeroSpec C' ≫ TangentBound.sqZeroSpecMap (M := M) h ≫ Z =
      (Over.map (sqZeroReduction k (Module.Dual k M))).map (specOver.map h) ≫
        (TangentBound.toSqZeroSpec C ≫ Z) := by
    apply Over.OverMorphism.ext
    simp only [TangentBound.toSqZeroSpec, TangentBound.sqZeroSpecMap, Over.comp_left,
      Over.homMk_left, Over.map_map_left, specOver.map, sqZeroReduction, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map f ≫ Z.left) (CommRingCat.hom_ext (by ext; simp))
  rw [h1, hZ, hbc.pointEquiv_apply, hbc.pointEquiv_apply]
  apply Over.OverMorphism.ext; simp [Functor.map_comp, Category.assoc]

omit [NumberField F] [IsTotallyReal F] in
lemma isSqZeroExt_sqZeroMap2 {k M Q' : Type} [Field k] [AddCommGroup M] [Module k M]
    [CommRing Q'] [Algebra k Q'] :
    IsSqZeroExt (CommRingCat.ofHom
      (TangentBound.sqZeroMap (M := M) (TrivSqZeroExt.fstHom k Q' Q'))) := by
  let s : Q' →ₗ[k] TrivSqZeroExt Q' Q' := (TrivSqZeroExt.inlAlgHom k Q' Q').toLinearMap
  have hs : ∀ x : Q', TrivSqZeroExt.fstHom k Q' Q' (s x) = x := fun _ ↦ rfl
  refine ⟨fun y ↦ ⟨TrivSqZeroExt.inl (s y.fst) + TrivSqZeroExt.inr (s ∘ₗ y.snd),
      TrivSqZeroExt.ext (by simp [hs]) (LinearMap.ext fun m ↦ by simp [hs])⟩,
    fun {a b} ha hb ↦ ?_⟩
  change TangentBound.sqZeroMap (M := M) (TrivSqZeroExt.fstHom k Q' Q') a = 0 at ha
  change TangentBound.sqZeroMap (M := M) (TrivSqZeroExt.fstHom k Q' Q') b = 0 at hb
  have ha1 : TrivSqZeroExt.fstHom k Q' Q' a.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst ha
  have hb1 : TrivSqZeroExt.fstHom k Q' Q' b.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hb
  have ha2 (m : M) : TrivSqZeroExt.fstHom k Q' Q' (a.snd m) = 0 := by
    simpa using LinearMap.congr_fun (congrArg TrivSqZeroExt.snd ha) m
  have hb2 (m : M) : TrivSqZeroExt.fstHom k Q' Q' (b.snd m) = 0 := by
    simpa using LinearMap.congr_fun (congrArg TrivSqZeroExt.snd hb) m
  exact TrivSqZeroExt.ext (isSqZeroExt_fstHom.mul_eq_zero ha1 hb1)
    (LinearMap.ext fun m ↦ by
      simp [isSqZeroExt_fstHom.mul_eq_zero ha1 (hb2 m),
        isSqZeroExt_fstHom.mul_eq_zero hb1 (ha2 m)])

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_p_kill {g : ℕ}
    {k : Type} [Field k] {p : ℕ} [CharP k p]
    {M : Type} [AddCommGroup M] [Module k M]
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M)))))
    [AddGrpObj B] [IsCommAddMonObj B]
    (hB_sm : SmoothOfRelativeDimension g B.hom)
    {C : Type} [CommRing C] [Algebra k C] {C' : CommRingCat}
    (ψ : CommRingCat.of (TrivSqZeroExt C (M →ₗ[k] C)) ⟶ C') [IsSqZeroExt ψ]
    {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B}
    (hZ : IsInfinitesimal ψ Z) : p • Z = 0 :=
  hZ.nsmul_eq_zero hB_sm
    (Over.homMk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) :
      _ ⟶ Over.mk (𝟙 (Spec (.of (TrivSqZeroExt k (Module.Dual k M))))))
    (by rw [← map_natCast (algebraMap k (TrivSqZeroExt C (M →ₗ[k] C))), CharP.cast_eq_zero, map_zero])

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_comp_sub {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M))))) [AddGrpObj B] [IsCommAddMonObj B]
    {C : Type} [CommRing C] [Algebra k C]
    (Y₁ Y₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B)
    (hY : TangentBound.toSqZeroSpec C ≫ Y₁ = TangentBound.toSqZeroSpec C ≫ Y₂) :
    IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom)
      (Y₁ - Y₂) := by
  have h0 : TangentBound.toSqZeroSpec C ≫ (Y₁ - Y₂) = 0 := by rw [AddGrpObj.comp_sub, hY, sub_self]
  simp only [IsInfinitesimal, eq_zero_iff_factors_zero_section] at h0 ⊢; exact h0

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_smul_sub {k : Type} [Field k] (p : ℕ)
    {M : Type} [AddCommGroup M] [Module k M]
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M))))) [AddGrpObj B] [IsCommAddMonObj B]
    {C : Type} [CommRing C] [Algebra k C]
    (Y₁ Y₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B)
    (h : p • (Y₁ - Y₂) = 0) : p • Y₁ = p • Y₂ := by
  rw [smul_sub, sub_eq_zero] at h; exact h

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_p_unique {g : ℕ}
    {k : Type} [Field k] {p : ℕ} [CharP k p]
    {M : Type} [AddCommGroup M] [Module k M]
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M)))))
    [AddGrpObj B] [IsCommAddMonObj B]
    (hB_sm : SmoothOfRelativeDimension g B.hom)
    {C : Type} [CommRing C] [Algebra k C]
    (Y₁ Y₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B)
    (hY : TangentBound.toSqZeroSpec C ≫ Y₁ = TangentBound.toSqZeroSpec C ≫ Y₂) :
    p • Y₁ = p • Y₂ :=
  rmModuli2_deform_smul_sub p B Y₁ Y₂
    (rmModuli2_deform_p_kill B hB_sm _ (rmModuli2_deform_comp_sub B Y₁ Y₂ hY))

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_deform_inf_abs {S : Scheme.{0}} (A : Over S) [AddObj A]
    {k : Type} [Field k] (p : ℕ)
    {M : Type} [AddCommGroup M] [Module k M]
    {τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ S}
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M)))))
    [AddGrpObj B] [IsCommAddMonObj B]
    (coun : (Over.map τ).obj B ⟶ A)
    {C : Type} [CommRing C] [Algebra k C]
    (hcoun_zero :
      (Over.map τ).map (0 : (Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C) ⟶ B) ≫
        coun =
      (0 : (Over.map τ).obj ((Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C)) ⟶ A))
    {Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B}
    {y' : (Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C) ⟶ B}
    (hY : TangentBound.toSqZeroSpec C ≫ Y = y') (hy' : p • y' = 0) :
    IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom)
      ((Over.map τ).map (p • Y) ≫ coun) := by
  let U₀ : Over S := Over.mk
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom) ≫
      ((Over.map τ).obj (Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))))).hom)
  let h_iso : U₀ ⟶ (Over.map τ).obj ((Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C)) :=
    Over.homMk (𝟙 (Spec (.of C))) (by
      erw [Category.id_comp]
      dsimp only [U₀, Over.map_obj_hom, specOver, sqZeroReduction, specMap]
      change (Spec.map _ ≫ Spec.map _) ≫ τ = Spec.map _ ≫ Spec.map _ ≫ τ
      rw [← Spec.map_comp, ← Category.assoc (Spec.map _), ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (Spec.map · ≫ τ) (CommRingCat.hom_ext (RingHom.ext fun _ ↦ by
        simp [TangentBound.sqZeroMap_apply])))
  have h_dom :
      (Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom)) :
        U₀ ⟶ (Over.map τ).obj (Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))))) =
      h_iso ≫ (Over.map τ).map (TangentBound.toSqZeroSpec C) :=
    Over.OverMorphism.ext (by
      change Spec.map _ = 𝟙 _ ≫ Spec.map _
      rw [Category.id_comp])
  dsimp only [IsInfinitesimal]
  rw [h_dom, Category.assoc, ← Functor.map_comp_assoc, comp_nsmul, hY, hy',
    hcoun_zero, AddMonObj.comp_zero]


end Lib.HilbertModularForms.Geometry.Engine
