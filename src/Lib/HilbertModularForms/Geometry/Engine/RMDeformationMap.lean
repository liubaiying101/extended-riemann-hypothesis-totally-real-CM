module

public import Lib.HilbertModularForms.Geometry.Engine.RMPTorsionHopf
import Lib.HilbertModularForms.Geometry.Engine.RMPointRigidity
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.Deformation.TangentBound
import Lib.Speed
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Equivariant Deformation Injection `M ↪ (Fin g → Prim(H_inv))`

Given a first-order deformation `τ : Spec (k ⊕ M*) ⟶ X.U_ab.toScheme` of a rigid geometric fibre
`x₀` in ODD prime characteristic `p ≠ 2`, constant over `Spec O` and with no nonzero constant
directions `l ∈ M`, lifts the universal `p`-torsion point `D.ι` componentwise on Artinian local
factors of `D.S`, applies `p •` and Lie coordinates `z`, and constructs an injective `k`-linear
`𝓞_F`-equivariant map `κ : M →ₗ[k] (Fin g → primSubmodule D.H_inv)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat DualNumber Limits Matrix Module NumberField Over
  TrivSqZeroExt
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isLocalRing_quot_maximalPow {R : Type} [CommRing R] (I : Ideal R) [I.IsMaximal]
    {n : ℕ} (hn : n ≠ 0) : IsLocalRing (R ⧸ I ^ n) := by
  have : Nontrivial (R ⧸ I ^ n) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top ‹_›) (Ideal.pow_le_self hn))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have unit_of_not_mem {a : R} (ha : a ∉ I) : IsUnit (Ideal.Quotient.mk (I ^ n) a) := by
    have htop : I ⊔ Ideal.span {a} = ⊤ := by_contra fun h ↦ ha ((le_sup_right.trans (‹I.IsMaximal›.eq_of_le h le_sup_left).ge) (Ideal.subset_span rfl))
    obtain ⟨m, hm, s, hs, hms⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top); obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
    let u := Ideal.Quotient.mk (I ^ n) m
    have hu : u ^ n = 0 := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hm n
    have h1u : IsUnit (1 - u) := IsUnit.of_mul_eq_one (∑ j ∈ Finset.range n, u ^ j) <| by have := geom_sum_mul_neg u n; rwa [hu, sub_zero, mul_comm] at this
    have hmul : Ideal.Quotient.mk (I ^ n) c * Ideal.Quotient.mk (I ^ n) a = 1 - u := by rw [← map_mul, eq_sub_iff_add_eq', ← map_add, mul_comm, hms, map_one]
    exact isUnit_of_mul_isUnit_right (hmul.symm ▸ h1u)
  by_cases hr : r ∈ I <;> [right; left]
  · exact unit_of_not_mem fun h ↦ ‹I.IsMaximal›.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem hr h))
  · exact unit_of_not_mem hr

private lemma artinian_local_factors {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [Nontrivial R] :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → Type) (_ : ∀ α, CommRing (S α)) (_ : ∀ α, Algebra k (S α))
      (_ : ∀ α, IsLocalRing (S α)) (_ : ∀ α, FiniteDimensional k (S α)) (e : R ≃ₐ[k] ∀ α, S α),
      ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] (f : R →ₐ[k] C),
        ∃ (α : ι) (g : S α →ₐ[k] C), f = g.comp ((Pi.evalAlgHom k S α).comp e.toAlgHom) := by
  classical
  have : IsArtinianRing R := IsArtinianRing.of_finite k R; let : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_nilradical R
  have hN1 : nilradical R ^ (N + 1) = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans hN.le)
  let S : MaximalSpectrum R → Type := fun I ↦ R ⧸ I.asIdeal ^ (N + 1)
  have (I : MaximalSpectrum R) : IsLocalRing (S I) := isLocalRing_quot_maximalPow I.asIdeal (Nat.succ_ne_zero N)
  have (I : MaximalSpectrum R) : FiniteDimensional k (S I) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ k _).toLinearMap Ideal.Quotient.mk_surjective
  let e : R ≃ₐ[k] ∀ I, S I := (((AlgEquiv.quotientBot R R).symm.trans (Ideal.quotientEquivAlgOfEq R hN1.symm)).trans
    (IsArtinianRing.quotNilradicalPowEquivPi R (N + 1))).restrictScalars k
  refine ⟨MaximalSpectrum R, inferInstance, S, inferInstance, inferInstance, inferInstance, inferInstance, e, fun C _ _ _ f ↦ ?_⟩
  let idem (I : MaximalSpectrum R) : R := e.symm (Pi.single I 1)
  have hsum : ∑ I, f (idem I) = 1 := by rw [← map_sum, ← map_one f]; congr 1; apply e.injective; ext I; simp [idem]
  obtain ⟨α, -, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hsum one_ne_zero)
  have hα_idem : f (idem α) * (1 - f (idem α)) = 0 := by
    have hid : idem α * idem α = idem α := e.injective (by ext I; by_cases h : I = α <;> [subst h; skip] <;> simp [idem, *])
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
  have hx : e.symm (Pi.single α (e x α)) = idem α * x := e.injective (by ext I; by_cases h : I = α <;> [subst h; skip] <;> simp [idem, *])
  simp [g, hx, hα_one]

private lemma isLocalRing_rmTruncPoly {k : Type} [Field k] {g p : ℕ} [Fact p.Prime] [CharP k p] : IsLocalRing (RMTruncPoly k g p) := by
  let aug := rmTruncPolyEvalZero k g p; have : Nontrivial (RMTruncPoly k g p) := aug.toRingHom.domain_nontrivial
  have h_nil (x : RMTruncPoly k g p) : IsNilpotent (x - algebraMap k _ (aug x)) := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x; let IX : Ideal (MvPolynomial (Fin g) k) := Ideal.span (Set.range MvPolynomial.X)
    have hq_mem : q - MvPolynomial.C (MvPolynomial.aeval 0 q) ∈ IX := by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => simpa [map_add, sub_add_sub_comm] using add_mem h₁ h₂
      | mul_X p₁ i _ => simpa [MvPolynomial.aeval_X] using Ideal.mul_mem_left IX p₁ (Ideal.subset_span ⟨i, rfl⟩)
    have h_le : Ideal.span (Set.range fun i : Fin g ↦ (Ideal.Quotient.mk _ (MvPolynomial.X i) : RMTruncPoly k g p)) ≤ nilradical _ := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; refine ⟨p, ?_⟩
      change (Ideal.Quotient.mk _ (MvPolynomial.X i)) ^ p = 0; rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨i, rfl⟩
    let I : Ideal (MvPolynomial (Fin g) k) := Ideal.span (Set.range fun i : Fin g ↦ MvPolynomial.X i ^ p)
    have h_map := Ideal.mem_map_of_mem (Ideal.Quotient.mkₐ k I).toRingHom hq_mem
    rw [Ideal.map_span, ← Set.range_comp] at h_map; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h_map
    have h_eq : (Ideal.Quotient.mkₐ k I (q - MvPolynomial.C (MvPolynomial.aeval 0 q)) : RMTruncPoly k g p) =
        Ideal.Quotient.mk I q - algebraMap k _ (aug (Ideal.Quotient.mk I q)) := by simp [aug, rmTruncPolyEvalZero, Ideal.Quotient.mkₐ_eq_mk, map_sub]; rfl
    refine h_le ?_; rw [h_eq] at h_map; simpa [I, RMTruncPoly, Function.comp_def, Ideal.Quotient.mkₐ_eq_mk] using h_map
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  have unit_of_aug {y : RMTruncPoly k g p} (hy : aug y ≠ 0) : IsUnit y := by
    rw [← add_sub_cancel (algebraMap k _ (aug y)) y, add_comm]
    exact (h_nil y).isUnit_add_right_of_commute ((IsUnit.mk0 (aug y) hy).map (algebraMap k _)) (.all _ _)
  by_cases hx : aug x = 0 <;> [right; left] <;> exact unit_of_aug (by simp [*])

private lemma isSqZeroExt_sqZeroMap {k M C C' : Type} [Field k] [AddCommGroup M] [Module k M]
    [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')
    [hφ : IsSqZeroExt (CommRingCat.ofHom φ.toRingHom)] (s : C' →ₗ[k] C) (hs : ∀ x, φ (s x) = x) :
    IsSqZeroExt (CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) φ)) where
  coe_surjective y := ⟨TrivSqZeroExt.inl (s y.1) + TrivSqZeroExt.inr (s ∘ₗ y.2), TrivSqZeroExt.ext (by simp [hs]; rfl) (LinearMap.ext fun m ↦ by simp [hs]; rfl)⟩
  mul_eq_zero {a b} ha hb := by
    change TangentBound.sqZeroMap (M := M) φ a = 0 at ha; change TangentBound.sqZeroMap (M := M) φ b = 0 at hb
    have ha1 : φ (TrivSqZeroExt.fst a) = 0 := by simpa using congrArg TrivSqZeroExt.fst ha
    have hb1 : φ (TrivSqZeroExt.fst b) = 0 := by simpa using congrArg TrivSqZeroExt.fst hb
    have ha2 (m : M) : φ (TrivSqZeroExt.snd a m) = 0 := by simpa using LinearMap.congr_fun (congrArg TrivSqZeroExt.snd ha) m
    have hb2 (m : M) : φ (TrivSqZeroExt.snd b m) = 0 := by simpa using LinearMap.congr_fun (congrArg TrivSqZeroExt.snd hb) m
    exact TrivSqZeroExt.ext (hφ.mul_eq_zero ha1 hb1) (LinearMap.ext fun m ↦ by simp [hφ.mul_eq_zero ha1 (hb2 m), hφ.mul_eq_zero hb1 (ha2 m)])

theorem exists_rm_deformation_injection {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (h_rig : RMHasSpanningCoords X x₀)
    (D : RMPTorsionHopfData X p x₀)
    {W : X.U_ab.toScheme.Opens} (hW : IsAffineOpen W)
    {φ₀ : Γ(X.U_ab.toScheme, W) ⟶ .of k} (hφ₀ : Spec.map φ₀ ≫ hW.fromSpec = x₀)
    {V : X.A_U.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(X.U_ab.toScheme, W)}
    (hlie : IsLieChart X.A_U hW.fromSpec V z m)
    {M : Type} [AddCommGroup M] [Module k M]
    (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ X.U_ab.toScheme)
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = x₀)
    (hbase : τ ≫ X.U_ab.ι ≫ C.scheme.hom =
      specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k M))) ≫
        x₀ ≫ X.U_ab.ι ≫ C.scheme.hom)
    (hconst : ∀ l : M,
      specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ → l = 0) :
    ∃ κ : M →ₗ[k] (Fin (Module.finrank ℚ F) → primSubmodule D.H_inv),
      Function.Injective κ ∧
      ∀ (l : M) (a : 𝓞 F) (j : Fin (Module.finrank ℚ F)),
        D.α_act a (κ l j).val.val =
          ∑ t : Fin (Module.finrank ℚ F), φ₀.hom (m a j t) • (κ l t).val.val := by
  let g := Module.finrank ℚ F; let Rτ := TrivSqZeroExt k (Module.Dual k M); have : IsLocalRing Rτ := TrivSqZeroExt.isLocalRing
  have h_τ_W : LandsIn τ W := isSqZeroExt_fstHom.landsIn_of_comp <| by rw [hred, ← hW.opensRange_fromSpec, ← hφ₀]; exact landsIn_opensRange.mpr ⟨φ₀, rfl⟩
  obtain ⟨φ_τ, hφ_τ⟩ := landsIn_opensRange.mp (by rwa [hW.opensRange_fromSpec])
  have hφ_fst : φ_τ ≫ CommRingCat.ofHom (fstHom k k (Module.Dual k M)).toRingHom = φ₀ := by
    apply Spec.map_inj.mp; apply (cancel_mono hW.fromSpec).mp; rw [Spec.map_comp_assoc, hφ_τ, hred, hφ₀]
  let hbc_red := rmConcreteFamily_fiberMap_isGroupBaseChange X hred; let hbc_τ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) τ
  have h_spec_comp {A B C' : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C'] [Algebra k C']
      (f : A →ₐ[k] B) (h : B →ₐ[k] C') : specOver.map (h.comp f) = specOver.map h ≫ specOver.map f := OverMorphism.ext (by simp [specOver.map, ← Spec.map_comp]; rfl)
  have h_point_lift {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (y : specOver k C ⟶ X.fiber x₀) :
      ∃ Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ X.fiber τ, TangentBound.toSqZeroSpec C ≫ Y = hbc_red.pointEquiv y := by
    let y' := hbc_red.pointEquiv y
    obtain ⟨V', z', hmem, hchart⟩ := exists_isEtaleChart (y'.left (IsLocalRing.closedPoint C)) (rmConcreteFamily_fiber_smoothOfRelativeDimension X τ)
    obtain ⟨Y, ⟨hY_red, -⟩, -⟩ := hchart (t := specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C)))
      y'.left (TrivSqZeroExt.inl ∘ _) (landsIn_iff_mem.mpr hmem) ((Over.w y').trans (TangentBound.toSqZeroSpec C).w.symm) rfl
    exact ⟨Y, OverMorphism.ext hY_red⟩
  have h_sq_nat {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (h : C →ₐ[k] C')
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ X.fiber τ} {y : specOver k C ⟶ X.fiber x₀}
      (hZ : TangentBound.toSqZeroSpec C ≫ Z = hbc_red.pointEquiv y) :
      TangentBound.toSqZeroSpec C' ≫ TangentBound.sqZeroSpecMap (M := M) h ≫ Z = hbc_red.pointEquiv (specOver.map h ≫ y) := by
    have h1 : TangentBound.toSqZeroSpec C' ≫ TangentBound.sqZeroSpecMap (M := M) h ≫ Z =
        (Over.map (sqZeroReduction k (Module.Dual k M))).map (specOver.map h) ≫ (TangentBound.toSqZeroSpec C ≫ Z) := by
      apply OverMorphism.ext; simp only [TangentBound.toSqZeroSpec, TangentBound.sqZeroSpecMap, Over.comp_left,
        Over.homMk_left, Over.map_map_left, specOver.map, sqZeroReduction, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map f ≫ Z.left) (CommRingCat.hom_ext (by ext; simp))
    rw [h1, hZ, hbc_red.pointEquiv_apply, hbc_red.pointEquiv_apply]; apply OverMorphism.ext; simp [Functor.map_comp, Category.assoc]
  have h_p_kill {C : Type} [CommRing C] [Algebra k C] {C' : CommRingCat} (ψ : CommRingCat.of (TrivSqZeroExt C (M →ₗ[k] C)) ⟶ C') [IsSqZeroExt ψ]
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ X.fiber τ} (hZ : IsInfinitesimal ψ Z) : p • Z = 0 :=
    hZ.nsmul_eq_zero (rmConcreteFamily_fiber_smoothOfRelativeDimension X τ)
      (Over.homMk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) : _ ⟶ Over.mk (𝟙 (Spec (.of Rτ))))
      (by rw [← map_natCast (algebraMap k (TrivSqZeroExt C (M →ₗ[k] C))), CharP.cast_eq_zero, map_zero])
  have h_p_unique {C : Type} [CommRing C] [Algebra k C] (Y₁ Y₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ X.fiber τ)
      (hY : TangentBound.toSqZeroSpec C ≫ Y₁ = TangentBound.toSqZeroSpec C ≫ Y₂) : p • Y₁ = p • Y₂ := by
    have h0 : TangentBound.toSqZeroSpec C ≫ (Y₁ - Y₂) = 0 := by rw [AddGrpObj.comp_sub, hY, sub_self]
    have h_inf : IsInfinitesimal (CommRingCat.ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) (Y₁ - Y₂) := by
      simp only [IsInfinitesimal, ↓eq_zero_iff_factors_zero_section] at h0 ⊢; exact h0
    exact sub_eq_zero.mp (by simpa [smul_sub] using h_p_kill _ h_inf)
  have h_inf_τ {C : Type} [CommRing C] [Algebra k C] {Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ X.fiber τ}
      {y : specOver k C ⟶ X.fiber x₀} (hY : TangentBound.toSqZeroSpec C ≫ Y = hbc_red.pointEquiv y) (hy : p • y = 0) :
      IsInfinitesimal (CommRingCat.ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) (hbc_τ.pointEquiv (p • Y)) := by
    have h1 : TangentBound.toSqZeroSpec C ≫ (p • Y) = 0 := by rw [comp_nsmul, hY, ← map_nsmul, hy, map_zero]
    have h2 : IsInfinitesimal (CommRingCat.ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) (p • Y) := by
      simp only [IsInfinitesimal, ↓eq_zero_iff_factors_zero_section] at h1 ⊢; exact h1
    have h3 := congrArg hbc_τ.pointEquiv h2
    rw [map_zero, hbc_τ.pointEquiv_apply, Functor.map_comp, Category.assoc, ← hbc_τ.pointEquiv_apply] at h3
    exact OverMorphism.ext (congrArg CommaMorphism.left h3)
  have h_lie_spec (C : Type) [CommRing C] [Algebra k C] : Spec.map (φ_τ ≫ CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ≫ hW.fromSpec =
      specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C)) ≫ τ := by rw [Spec.map_comp_assoc, hφ_τ]
  have : Nontrivial D.S := D.H.counit.toRingHom.domain_nontrivial
  obtain ⟨ι, _, S_loc, _, _, _, _, e, h_fac⟩ := artinian_local_factors (k := k) (R := D.S); let π (α : ι) : D.S →ₐ[k] S_loc α := (Pi.evalAlgHom k S_loc α).comp e.toAlgHom
  have h_p_fac {C : Type} [CommRing C] [Algebra k C] (f : D.S →ₐ[k] C) : p • (specOver.map f ≫ D.ι) = 0 := by
    rw [← AddMonObj.comp_nsmul, (by simpa [comp_nsmul] using D.isKer.comp_eq_zero : p • D.ι = 0), AddMonObj.comp_zero]
  choose Y_α hY_α using fun α : ι ↦ h_point_lift (specOver.map (π α) ≫ D.ι)
  let κ₀ : M →ₗ[k] (Fin g → D.S) :=
    { toFun l j := e.symm fun α ↦ (tangentCoords z (hbc_τ.pointEquiv (p • Y_α α)) j).snd l
      map_add' l₁ l₂ := by ext j; simp only [LinearMap.map_add, Pi.add_apply]; rw [← map_add]; rfl
      map_smul' c l := by ext j; simp only [LinearMap.map_smul, Pi.smul_apply]; rw [← map_smul]; rfl }
  have h_coord_lift {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S →ₐ[k] C)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ X.fiber τ}
      (hZ : TangentBound.toSqZeroSpec C ≫ Z = hbc_red.pointEquiv (specOver.map f ≫ D.ι)) (l : M) (j : Fin g) :
      (tangentCoords z (hbc_τ.pointEquiv (p • Z)) j).snd l = f (κ₀ l j) := by
    obtain ⟨α, h, rfl⟩ := h_fac C f; let Z' := TangentBound.sqZeroSpecMap (M := M) h ≫ Y_α α
    have hZ' : TangentBound.toSqZeroSpec C ≫ Z' = hbc_red.pointEquiv (specOver.map (h.comp (π α)) ≫ D.ι) := by
      simpa [h_spec_comp, Category.assoc] using h_sq_nat h (hY_α α)
    rw [h_p_unique Z Z' (hZ.trans hZ'.symm)]
    have h_comp : hbc_τ.pointEquiv (p • Z') = (Over.map τ).map (TangentBound.sqZeroSpecMap (M := M) h) ≫ hbc_τ.pointEquiv (p • Y_α α) := by
      dsimp only [Z']; rw [map_nsmul, hbc_τ.pointEquiv_apply, Functor.map_comp, Category.assoc, ← hbc_τ.pointEquiv_apply, ← comp_nsmul, ← map_nsmul]
    rw [h_comp, IsEtaleChart.tangentCoords_comp (hlie.zero_landsIn (h_lie_spec (S_loc α))) (h_inf_τ (hY_α α) (h_p_fac _)) _ rfl]; simp [κ₀]
  have h_equiv (l : M) (a : 𝓞 F) (j : Fin g) : D.α_act a (κ₀ l j) = ∑ t : Fin g, φ₀.hom (m a j t) • κ₀ l t := by
    apply e.injective; ext α
    have h_lift_a : TangentBound.toSqZeroSpec (S_loc α) ≫ (a • Y_α α) = hbc_red.pointEquiv (specOver.map ((π α).comp (D.α_act a)) ≫ D.ι) := by
      rw [ModuleObj.comp_smul, hY_α α, ← LinearEquiv.map_smul]; congr 1; rw [h_spec_comp (D.α_act a) (π α), Category.assoc, D.α_act_spec, ModuleObj.comp_smul]
    have h_inf := h_inf_τ (hY_α α) (h_p_fac _)
    have h_fst (t : Fin g) : (tangentCoords z (hbc_τ.pointEquiv (p • Y_α α)) t).fst = 0 := IsEtaleChart.map_tangentCoords_eq_zero (hlie.zero_landsIn (h_lie_spec (S_loc α))) h_inf t
    have h_lhs := h_coord_lift ((π α).comp (D.α_act a)) h_lift_a l j
    rw [smul_comm p a (Y_α α), hbc_τ.pointEquiv.map_smul, ((hlie.2 (h_lie_spec (S_loc α))).2 h_inf).1 a, Matrix.mulVec, dotProduct] at h_lhs
    simp only [TrivSqZeroExt.snd_sum, Matrix.map_apply, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
      TangentBound.sqZeroMap_apply, Algebra.ofId_apply, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, h_fst] at h_lhs
    have h_coeff (t : Fin g) : (φ_τ.hom (m a j t)).fst = φ₀.hom (m a j t) := ConcreteCategory.congr_hom hφ_fst (m a j t)
    simpa [κ₀, π, h_coeff, Algebra.smul_def, map_sum, map_smul] using h_lhs.symm
  have h_prim (l : M) (j : Fin g) : κ₀ l j ∈ primSubmodule D.H := by
    have : Nontrivial (TensorProduct k D.S D.S) := RingHom.domain_nontrivial
      ((Algebra.TensorProduct.lid k k).toAlgHom.comp (Algebra.TensorProduct.map D.H.counit D.H.counit)).toRingHom
    obtain ⟨γ, _, R_loc, _, _, _, _, e₂, _⟩ := artinian_local_factors (k := k) (R := TensorProduct k D.S D.S); apply e₂.injective; ext c
    let q : TensorProduct k D.S D.S →ₐ[k] R_loc c := (Pi.evalAlgHom k R_loc c).comp e₂.toAlgHom
    let f₀ := q.comp D.H.comul; let f₁ := q.comp Algebra.TensorProduct.includeLeft; let f₂ := q.comp Algebra.TensorProduct.includeRight
    obtain ⟨Z₁, hZ₁⟩ := h_point_lift (specOver.map f₁ ≫ D.ι); obtain ⟨Z₂, hZ₂⟩ := h_point_lift (specOver.map f₂ ≫ D.ι)
    have hZ₀ : TangentBound.toSqZeroSpec (R_loc c) ≫ (Z₁ + Z₂) = hbc_red.pointEquiv (specOver.map f₀ ≫ D.ι) := by
      rw [comp_add, hZ₁, hZ₂, ← map_add, h_spec_comp D.H.comul q, h_spec_comp _ q, h_spec_comp _ q, Category.assoc, Category.assoc, Category.assoc, ← comp_add, ← D.comul_spec]
    have h_add := hlie.tangentCoords_add (h_lie_spec (R_loc c)) (h_inf_τ hZ₁ (h_p_fac _)) (h_inf_τ hZ₂ (h_p_fac _)); rw [← map_add, ← smul_add] at h_add
    change q (D.H.comul (κ₀ l j)) = q (κ₀ l j ⊗ₜ[k] 1 + 1 ⊗ₜ[k] κ₀ l j); rw [map_add]; change f₀ (κ₀ l j) = f₁ (κ₀ l j) + f₂ (κ₀ l j)
    rw [← h_coord_lift f₀ hZ₀ l j, ← h_coord_lift f₁ hZ₁ l j, ← h_coord_lift f₂ hZ₂ l j]
    exact congrArg (fun x : M →ₗ[k] R_loc c ↦ x l) (congrArg TrivSqZeroExt.snd (congrFun h_add j))
  have h_quot (l : M) (j : Fin g) : frobeniusQuotMap D.H p (κ₀ l j) = 0 := by
    apply D.quotEquiv.injective; rw [map_zero]; let Q := RMTruncPoly k g p
    have : IsLocalRing Q := isLocalRing_rmTruncPoly; have : IsLocalRing (DualNumber Q) := TrivSqZeroExt.isLocalRing
    let q : D.S →ₐ[k] Q := D.quotEquiv.toAlgHom.comp (frobeniusQuotMap D.H p)
    refine rmTruncPoly_eq_zero_of_pderiv_eq_zero (q (κ₀ l j))
      (by dsimp only [q]; rw [AlgHom.comp_apply]; change rmTruncPolyEvalZero k g p (D.quotEquiv _) = 0; rw [D.quotEquiv_counit]
          exact counit_eq_zero_of_mem_primSubmodule D.H (h_prim l j)) fun t ↦ ?_
    obtain ⟨der, hder⟩ := exists_rmTruncPoly_pderiv_derivation (k := k) (g := g) (p := p) t; rw [← hder, Ideal.Quotient.mk_out]
    let ψ : Q →ₐ[k] DualNumber Q := der.liftTrivSqZeroExt (AlgHom.id k Q) (fun _ _ ↦ rfl) (fun _ _ ↦ mul_comm _ _)
    obtain ⟨Y_q, hY_q⟩ := h_point_lift (specOver.map q ≫ D.ι)
    obtain ⟨V', z', hmem, hchart⟩ := exists_isEtaleChart (Y_q.left (IsLocalRing.closedPoint (TrivSqZeroExt Q (M →ₗ[k] Q)))) (rmConcreteFamily_fiber_smoothOfRelativeDimension X τ)
    have hY_q_in : LandsIn Y_q.left V' := landsIn_iff_mem.mpr hmem
    let fstQ := fstHom k Q Q; let π_δ := CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) fstQ)
    have : IsSqZeroExt (CommRingCat.ofHom fstQ.toRingHom) := isSqZeroExt_fstHom
    have : IsSqZeroExt π_δ := isSqZeroExt_sqZeroMap fstQ (TrivSqZeroExt.inlAlgHom k Q Q).toLinearMap (fun _ ↦ rfl)
    let y₂_τ := hbc_red.pointEquiv (specOver.map (ψ.comp q) ≫ D.ι)
    have hy₂_red : Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ y₂_τ.left = Spec.map (CommRingCat.ofHom (fstHom Q Q (M →ₗ[k] Q)).toRingHom) ≫ Y_q.left := by
      have h_eq : y₂_τ = (Over.map (sqZeroReduction k (Module.Dual k M))).map (specOver.map ψ) ≫ (TangentBound.toSqZeroSpec Q ≫ Y_q) := by
        dsimp only [y₂_τ]; rw [h_spec_comp, Category.assoc, hbc_red.pointEquiv_apply, Functor.map_comp, Category.assoc, ← hbc_red.pointEquiv_apply, ← hY_q]
      have h_eq' := congrArg (Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ CommaMorphism.left ·) h_eq
      change _ = Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (fstHom Q Q (M →ₗ[k] Q)).toRingHom) ≫ Y_q.left at h_eq'
      have h_id : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom fstQ.toRingHom = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ Derivation.liftTrivSqZeroExt_fst _ _ _ _ x)
      rw [← Category.assoc, ← Spec.map_comp, h_id, Spec.map_id, Category.id_comp] at h_eq'; exact h_eq'
    have hy₂_in : LandsIn y₂_τ.left V' := isSqZeroExt_fstHom.landsIn_of_comp (hy₂_red ▸ hY_q_in.comp _)
    let z_Y (j : Fin g) := PointFn.ofSection (z' j) _ Y_q.left; let z_y (j : Fin g) := PointFn.ofSection (z' j) _ y₂_τ.left
    have h_agree (j : Fin g) : fstQ (z_y j) = (z_Y j).fst := (PointFn.isRegularOn_ofSection (z' j) (CommRingCat.ofHom fstQ.toRingHom) _ hy₂_in).symm.trans <| by
      rw [hy₂_red]; exact PointFn.isRegularOn_ofSection (z' j) (CommRingCat.ofHom (fstHom Q Q (M →ₗ[k] Q)).toRingHom) _ hY_q_in
    let l_lift (j : Fin g) := TrivSqZeroExt.inl (z_y j) + TrivSqZeroExt.inr ((TrivSqZeroExt.inlAlgHom k Q Q).toLinearMap ∘ₗ (z_Y j).snd)
    obtain ⟨Y₂', ⟨hY₂_δ, hY₂_coords⟩, -⟩ := hchart (ψ := π_δ) (t := specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q))))
      Y_q.left l_lift hY_q_in (by rw [Y_q.w]; dsimp only [specMap]; rw [← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ TrivSqZeroExt.ext
        (by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply]) (LinearMap.ext fun m ↦ by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply]))))
      (by ext j <;> simp [π_δ, l_lift, h_agree, TangentBound.sqZeroMap_apply, z_Y, fstQ])
    let Y₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q)))) ⟶ X.fiber τ := Over.homMk Y₂'.left Y₂'.w
    have hY₂ : TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₂ = y₂_τ := by
      have h_uniq := hchart (ψ := CommRingCat.ofHom fstQ.toRingHom) (t := (Over.map (sqZeroReduction k (Module.Dual k M)) (specOver k (DualNumber Q))).hom)
        (Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ y₂_τ.left) z_y (hy₂_red ▸ hY_q_in.comp _) (by rw [Category.assoc, y₂_τ.w])
        (by ext j; exact (PointFn.isRegularOn_ofSection (z' j) (CommRingCat.ofHom fstQ.toRingHom) _ hy₂_in).symm)
      have h1 : Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ (TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₂).left = Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ y₂_τ.left := by
        dsimp only [Y₂]; simp only [TangentBound.toSqZeroSpec, Over.comp_left, Over.homMk_left, hy₂_red, ← hY₂_δ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun f ↦ Spec.map f ≫ Y₂'.left) (CommRingCat.hom_ext (RingHom.ext fun _ ↦ by simp [π_δ, TangentBound.sqZeroMap_apply]))
      have h2 : (fun s ↦ PointFn.ofSection s _ (TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₂).left) ∘ z' = z_y := by
        funext j; have hY₂_in : LandsIn Y₂.left V' := IsSqZeroExt.landsIn_of_comp ‹_› (hY₂_δ.symm ▸ hY_q_in)
        simp only [Function.comp_apply, TangentBound.toSqZeroSpec, Over.comp_left, Over.homMk_left, Y₂, sqZeroReduction, specMap]
        rw [PointFn.isRegularOn_ofSection (z' j) _ Y₂'.left hY₂_in]; have hj := congrFun hY₂_coords j; dsimp only [Function.comp_apply] at hj
        rw [hj]; dsimp only [l_lift]; simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      exact OverMorphism.ext (congrArg CommaMorphism.left (h_uniq.unique ⟨h1, h2⟩ ⟨rfl, rfl⟩))
    let Y₁ := TangentBound.sqZeroSpecMap (M := M) (TrivSqZeroExt.inlAlgHom k Q Q) ≫ Y_q
    have hY₁ : TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₁ = hbc_red.pointEquiv (specOver.map ((TrivSqZeroExt.inlAlgHom k Q Q).comp q) ≫ D.ι) := by
      simpa [h_spec_comp, Category.assoc] using h_sq_nat (TrivSqZeroExt.inlAlgHom k Q Q) hY_q
    have h_diff_δ : IsInfinitesimal π_δ (Y₂ - Y₁) := by
      have hY₁_δ : Spec.map π_δ ≫ Y₁.left = Y_q.left := by
        simp only [Y₁, Over.comp_left, TangentBound.sqZeroSpecMap, Over.homMk_left, ← Spec.map_comp_assoc]
        have : CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) (TrivSqZeroExt.inlAlgHom k Q Q)) ≫ π_δ = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ TrivSqZeroExt.ext
          (by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply]) (LinearMap.ext fun m ↦ by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply]))
        rw [this, Spec.map_id, Category.id_comp]
      dsimp only [IsInfinitesimal]; rw [AddGrpObj.comp_sub, sub_eq_zero]; exact OverMorphism.ext (hY₂_δ.trans hY₁_δ.symm)
    have hp_eq : p • Y₂ = p • Y₁ := sub_eq_zero.mp (by simpa [smul_sub] using h_p_kill π_δ h_diff_δ)
    have hc1 := h_coord_lift (ψ.comp q) hY₂ l j; rw [hp_eq] at hc1
    have h_snd := congrArg TrivSqZeroExt.snd (hc1.symm.trans (h_coord_lift ((TrivSqZeroExt.inlAlgHom k Q Q).comp q) hY₁ l j))
    dsimp only [ψ, AlgHom.comp_apply] at h_snd; erw [Derivation.liftTrivSqZeroExt_snd] at h_snd; simpa [TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl] using h_snd
  have h_inv (l : M) (j : Fin g) : κ₀ l j ∈ frobeniusInvariantSubalg D.H p := mem_frobeniusInvariant_of_prim_of_quot_eq_zero D.H p (h_prim l j) (h_quot l j)
  let κ : M →ₗ[k] (Fin g → primSubmodule D.H_inv) :=
    { toFun l j := ⟨⟨κ₀ l j, h_inv l j⟩, by
        obtain ⟨r, hr⟩ := (frobeniusInvariantSubalg D.H p).val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
        have hra (a) : r ((frobeniusInvariantSubalg D.H p).val a) = a := LinearMap.congr_fun hr a
        have hr_inv (x : TensorProduct k (frobeniusInvariantSubalg D.H p) (frobeniusInvariantSubalg D.H p)) :
            TensorProduct.map r r (Algebra.TensorProduct.map (frobeniusInvariantSubalg D.H p).val (frobeniusInvariantSubalg D.H p).val x) = x := by
          induction x using TensorProduct.inductionOn with
          | tmul a b => rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, hra, hra] | add x y hx hy => rw [map_add, map_add, hx, hy]
        have h_eq : Algebra.TensorProduct.map (frobeniusInvariantSubalg D.H p).val (frobeniusInvariantSubalg D.H p).val (D.H_inv.comul ⟨κ₀ l j, h_inv l j⟩) =
            Algebra.TensorProduct.map (frobeniusInvariantSubalg D.H p).val (frobeniusInvariantSubalg D.H p).val (⟨κ₀ l j, h_inv l j⟩ ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ⟨κ₀ l j, h_inv l j⟩) := by
          rw [D.H_inv_comul, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]; exact h_prim l j
        have h_l := congrArg (TensorProduct.map r r) h_eq; rw [hr_inv, hr_inv] at h_l; exact h_l⟩
      map_add' l₁ l₂ := by ext j; simp
      map_smul' c l := by ext j; simp }
  refine ⟨κ, (injective_iff_map_eq_zero κ).mpr fun l hl ↦ hconst l ?_, h_equiv⟩
  have hκ0 : ∀ j, κ₀ l j = 0 := fun j ↦ congrArg (fun f ↦ (f j).val.val) hl
  let m_l := specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom; let z_l := m_l ≫ τ; let z₀ := specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀
  have hq₀ : sqZeroReduction k k ≫ z₀ = x₀ := by
    dsimp only [z₀, sqZeroReduction, specMap]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h_id : CommRingCat.ofHom ((fstHom k k k).toRingHom.comp (algebraMap k (TrivSqZeroExt k k))) = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun c ↦ by simp)
    rw [h_id, Spec.map_id, Category.id_comp]
  have hq : sqZeroReduction k k ≫ z_l = x₀ := by
    rw [← hred]; dsimp only [z_l, m_l, sqZeroReduction, specMap]; rw [← Category.assoc, ← Spec.map_comp]; exact congrArg (Spec.map · ≫ τ) (CommRingCat.hom_ext (by ext; simp))
  have h_base : z_l ≫ X.U_ab.ι ≫ C.scheme.hom = z₀ ≫ X.U_ab.ι ≫ C.scheme.hom := by
    rw [Category.assoc, hbase]; dsimp only [z_l, z₀, m_l, specMap]; rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (Spec.map · ≫ x₀ ≫ X.U_ab.ι ≫ C.scheme.hom) (CommRingCat.hom_ext (by ext <;> simp))
  obtain ⟨G, hG_add, hG_red, hG_agree⟩ := rm_drinfeld_lift_ringChar X hq₀ hq
  have : IsArtinianRing (TrivSqZeroExt k k) := IsArtinianRing.of_finite k _; have : Fact (p ≠ 0) := ⟨Nat.Prime.ne_zero Fact.out⟩
  have : IsIsogeny (p • 𝟙 (X.fiber z₀)) := rmConcreteFamily_isIsogeny_nsmul X z₀ Fact.out
  obtain ⟨ν, hν_add, hν⟩ := exists_isAdditive_comp_eq_of_isIsogeny (p • 𝟙 (X.fiber z₀)) G fun C _ _ _ _ _ y hy ↦ by
    algebraize [(algebraMap (TrivSqZeroExt k k) C).comp (inlHom k k)]; have : Module.Finite k C := Module.Finite.trans (TrivSqZeroExt k k) C
    let hz₀_bc := rmConcreteFamily_fiberMap_isGroupBaseChange X (rfl : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)
    let v : specOver k C ⟶ X.fiber x₀ := Over.homMk (V := (Over.map _).obj (specOver (TrivSqZeroExt k k) C))
      (𝟙 _) (by simp [← Spec.map_comp, ← CommRingCat.ofHom_comp]) ≫ hz₀_bc.pointEquiv y
    have hv : p • v = 0 := by simpa [v, map_nsmul, comp_nsmul] using congrArg (_ ≫ hz₀_bc.pointEquiv ·) hy
    obtain ⟨z_f, hz_f⟩ := D.isKer.exists_comp_eq v (by simpa [comp_nsmul] using hv)
    obtain ⟨f_v, rfl⟩ := specOver.map_bijective.surjective z_f; obtain ⟨Y_v, hY_v⟩ := h_point_lift (specOver.map f_v ≫ D.ι)
    let θ := (liftEquivOfComm (A := C) ⟨(algebraMap (TrivSqZeroExt k k) C (ε : TrivSqZeroExt k k)) • LinearMap.applyₗ' (R := k) C l, by simp [smul_smul]⟩).1
    let d : (Over.map m_l).obj (specOver (TrivSqZeroExt k k) C) ⟶ Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) :=
      Over.homMk (specMap θ) (Spec.homEquiv.injective (by
        ext; simp [m_l, θ, TrivSqZeroExt.map, Algebra.smul_def, RingHom.algebraMap_toAlgebra, ↓TrivSqZeroExt.lift_def, ↓TrivSqZeroExt.algebraMap_eq_inl']; exact mul_comm _ _))
    let hz_l_bc := rmConcreteFamily_fiberMap_isGroupBaseChange X (rfl : m_l ≫ τ = z_l); let y' : specOver (TrivSqZeroExt k k) C ⟶ X.fiber z_l := hz_l_bc.pointEquiv.symm (d ≫ Y_v)
    obtain ⟨_, ψ, _, -, _, ψ_ker, ψ_univ⟩ := exists_isReductionModEps (specOver (TrivSqZeroExt k k) C).hom
    have θ_red : CommRingCat.ofHom θ ≫ ψ = CommRingCat.ofHom (fstHom C C (M →ₗ[k] C)).toRingHom ≫ ψ := by ext; simp [θ, Algebra.smul_def, ψ_ker, -map_mul, ↓TrivSqZeroExt.lift_def]
    have h_agree : RMAgreeModEps X hq hq₀ _ y' y := fun B b s ↦ by
      rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]; apply OverMorphism.ext
      change s.left ≫ y'.left ≫ (X.toFamily z_l).left = 𝟙 (Spec B) ≫ s.left ≫ y.left ≫ (X.toFamily z₀).left
      have hl_l : (X.fiberMap (rfl : m_l ≫ τ = z_l)).left ≫ (X.toFamily τ).left = (X.toFamily z_l).left := (isGroupBaseChange_counit (O := 𝓞 F) τ).isPullback.lift_fst _ _ _
      have hl_red : (X.fiberMap hred).left ≫ (X.toFamily τ).left = (X.toFamily x₀).left := (isGroupBaseChange_counit (O := 𝓞 F) τ).isPullback.lift_fst _ _ _
      have hl_0 : (X.fiberMap (rfl : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)).left ≫ (X.toFamily x₀).left = (X.toFamily z₀).left :=
        (isGroupBaseChange_counit (O := 𝓞 F) x₀).isPullback.lift_fst _ _ _
      have hy'_eq : y'.left ≫ (X.fiberMap (rfl : m_l ≫ τ = z_l)).left = (d ≫ Y_v).left := by
        have h := congrArg CommaMorphism.left (hz_l_bc.pointEquiv.apply_symm_apply (d ≫ Y_v)); simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] using h
      have hYv' : Spec.map (CommRingCat.ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) ≫ Y_v.left = (specOver.map f_v ≫ D.ι).left ≫ (X.fiberMap hred).left := by
        have h := congrArg CommaMorphism.left hY_v; simpa only [TangentBound.toSqZeroSpec, Over.comp_left, Over.homMk_left, IsGroupBaseChange.pointEquiv_apply, Over.map_map_left] using h
      have hv_left : y.left ≫ (X.fiberMap (rfl : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)).left = v.left := by simp [v, IsGroupBaseChange.pointEquiv_apply]
      obtain ⟨s', hs'⟩ := ψ_univ s.w; rw [Category.id_comp, ← hl_0, ← Category.assoc y.left, hv_left]
      conv_lhs =>
        rw [← hl_l, ← Category.assoc y'.left, hy'_eq, Over.comp_left, show d.left = Spec.map (CommRingCat.ofHom θ) from rfl, ← hs']
        simp only [Category.assoc]
        rw [← Spec.map_comp_assoc, θ_red, Spec.map_comp_assoc, ← Category.assoc s', hs', ← Category.assoc (Spec.map _), hYv', Category.assoc, hl_red, hz_f]
    rw [hG_agree _ y' y h_agree]; apply hz_l_bc.pointEquiv.injective; rw [map_nsmul, LinearEquiv.map_zero, hz_l_bc.pointEquiv.apply_symm_apply, ← comp_nsmul]
    have h_peq : hbc_τ.pointEquiv (d ≫ (p • Y_v)) = (Over.map τ).map d ≫ hbc_τ.pointEquiv (p • Y_v) := by rw [hbc_τ.pointEquiv_apply, Functor.map_comp, Category.assoc, ← hbc_τ.pointEquiv_apply]
    have h_d_inf : IsInfinitesimal ψ (hbc_τ.pointEquiv (d ≫ (p • Y_v))) := h_peq ▸ (h_inf_τ hY_v (h_p_fac _)).precomp ((Over.map τ).map d) rfl ψ θ_red
    have h_coords_0 : tangentCoords z (hbc_τ.pointEquiv (d ≫ (p • Y_v))) = 0 := by
      rw [h_peq]; ext j; have h_inf_v := h_inf_τ hY_v (h_p_fac _)
      have h_zero_fst : (tangentCoords z (hbc_τ.pointEquiv (p • Y_v)) j).fst = 0 := IsEtaleChart.map_tangentCoords_eq_zero (hlie.zero_landsIn (h_lie_spec C)) h_inf_v j
      have h_zero_snd : (tangentCoords z (hbc_τ.pointEquiv (p • Y_v)) j).snd l = 0 := by rw [h_coord_lift f_v hY_v l j, hκ0 j, map_zero]
      have hcj := congrFun (IsEtaleChart.tangentCoords_comp (z := z) (hlie.zero_landsIn (h_lie_spec C)) h_inf_v ((Over.map τ).map d) rfl) j
      rw [hcj]; dsimp only [Function.comp_apply]
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (tangentCoords z (hbc_τ.pointEquiv (p • Y_v)) j), h_zero_fst, TrivSqZeroExt.inl_zero, zero_add]
      simp [θ, TrivSqZeroExt.lift_def, -map_nsmul]; erw [h_zero_snd, smul_zero]
    have h_spec_C : Spec.map (φ_τ ≫ CommRingCat.ofHom (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ CommRingCat.ofHom (algebraMap (TrivSqZeroExt k k) C)) ≫ hW.fromSpec =
        ((Over.map τ).obj ((Over.map m_l).obj (specOver (TrivSqZeroExt k k) C))).hom := by simp [hφ_τ, m_l]
    exact hbc_τ.pointEquiv.map_eq_zero_iff.mp (hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero (hlie.zero_landsIn h_spec_C) h_d_inf h_coords_0)
  have hν_red : X.fiberMap hq₀ ≫ ν = X.fiberMap hq := by
    have : IsIsogeny (p • 𝟙 (X.fiber x₀)) := rmConcreteFamily_isIsogeny_nsmul X x₀ Fact.out; have : Epi (p • 𝟙 (X.fiber x₀)) := epi_of_epi_left _
    rw [← cancel_epi ((Over.map (sqZeroReduction k k)).map (p • 𝟙 (X.fiber x₀)))]
    have h_lhs : (Over.map (sqZeroReduction k k)).map (p • 𝟙 (X.fiber x₀)) ≫ X.fiberMap hq₀ = X.fiberMap hq₀ ≫ (p • 𝟙 (X.fiber z₀)) := by
      rw [comp_nsmul, Category.comp_id]; simpa [Nat.cast_smul_eq_nsmul] using (rmConcreteFamily_fiberMap_isGroupBaseChange X hq₀).linear.map_smul (p : 𝓞 F) (𝟙 (X.fiber x₀))
    have h_rhs : (Over.map (sqZeroReduction k k)).map (p • 𝟙 (X.fiber x₀)) ≫ X.fiberMap hq = p • X.fiberMap hq := by
      simpa [Nat.cast_smul_eq_nsmul] using (rmConcreteFamily_fiberMap_isGroupBaseChange X hq).linear.map_smul (p : 𝓞 F) (𝟙 (X.fiber x₀))
    rw [← Category.assoc, h_lhs, Category.assoc, hν, hG_red, h_rhs]
  exact (rm_eq_of_dualNumber_hom hT X hp2 h_rig rfl hq₀ hq h_base ν hν_red).symm

end Lib.HilbertModularForms.Geometry.Engine
