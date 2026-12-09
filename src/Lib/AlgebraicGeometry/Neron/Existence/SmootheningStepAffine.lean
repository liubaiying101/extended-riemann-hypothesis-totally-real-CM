module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DiscreteValuationRing.Length

@[expose] public section
noncomputable section
open TensorProduct KaehlerDifferential IsLocalRing
universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
theorem minorsIdeal_le_pow_mul_of_le_map_smul {R F : Type*} [CommRing R] [AddCommGroup F]
    [Module R F] {N N' : Submodule R F} (π : R) (D : F →ₗ[R] F) (h : N ≤ N'.map (π • D))
    (k : ℕ) :
    N.minorsIdeal k ≤ Ideal.span {π ^ k} * N'.minorsIdeal k := by
  refine Submodule.minorsIdeal_le_iff.mpr fun f v hv ↦ ?_; choose w hw hwv using fun i ↦ Submodule.mem_map.mp (h (hv i))
  rw [show (Matrix.of fun i j ↦ f j (v i)) = π • (Matrix.of fun i j ↦ (f j ∘ₗ D) (w i)) by ext i j; simp [← hwv i], Matrix.det_smul, Fintype.card_fin]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Submodule.det_mem_minorsIdeal _ hw)
section CotangentVanishing
variable {R P : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing P] [Algebra R P]
private theorem mem_span_sup_mul_of_tmul_D_eq_zero {π : R} (hπ : Irreducible π) (I M : Ideal P) (hπI : algebraMap R P π ∈ I) (hIM : I ≤ M)
    [Algebra (ResidueField R) (P ⧸ I)] [IsScalarTower R (ResidueField R) (P ⧸ I)] [Algebra.FormallySmooth (ResidueField R) (P ⧸ I)]
    {f : P} (hf : f ∈ I) (hdf : (1 : P ⧸ M) ⊗ₜ[P] KaehlerDifferential.D R P f = 0) : f ∈ Ideal.span {algebraMap R P π} ⊔ M * I := by
  let K : Ideal P := Ideal.span {algebraMap R P π} ⊔ M * I; have hKI : K ≤ I := sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hπI) Ideal.mul_le_right
  let Q := P ⧸ K; let S := P ⧸ I
  let : Algebra (ResidueField R) Q := (Ideal.Quotient.lift (maximalIdeal R) (algebraMap R Q) fun r hr ↦ by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hr); change Ideal.Quotient.mk K (algebraMap R P (π * c)) = 0; rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))).toAlgebra
  have : IsScalarTower R (ResidueField R) Q := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; let : Algebra Q S := (Ideal.Quotient.factor hKI).toAlgebra; have : IsScalarTower P Q S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ResidueField R) Q S := IsScalarTower.of_algebraMap_eq fun x ↦ by obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x; change algebraMap (ResidueField R) S (residue R r) = Ideal.Quotient.factor hKI (algebraMap R Q r); rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (ResidueField R) S]; rfl
  have hLsq : (RingHom.ker (algebraMap Q S)) ^ 2 = ⊥ := (by rw [pow_two, eq_bot_iff, Ideal.mul_le]; intro a ha b hb; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b; rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hIM (Ideal.Quotient.eq_zero_iff_mem.mp ha)) (Ideal.Quotient.eq_zero_iff_mem.mp hb)))
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (ResidueField R) S) (IsScalarTower.toAlgHom (ResidueField R) Q S) (Ideal.Quotient.factor_surjective hKI) ⟨2, hLsq⟩
  let dP := ((derivationOfSectionOfKerSqZero (IsScalarTower.toAlgHom (ResidueField R) Q S) hLsq g (Algebra.FormallySmooth.comp_liftOfSurjective ..)).restrictScalars R).compAlgebraMap P
  let B : P →ₗ[P] Ω[P⁄R] →ₗ[P] RingHom.ker (IsScalarTower.toAlgHom (ResidueField R) Q S) := { toFun := fun p ↦ p • dP.liftKaehlerDifferential, map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ mul_smul _ _ _ }
  have hMker : M ≤ LinearMap.ker B := fun p hp ↦ LinearMap.ext fun ω ↦ Subtype.ext <| by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (dP.liftKaehlerDifferential ω).1; have hyI : y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by have h2 : Ideal.Quotient.factor hKI (dP.liftKaehlerDifferential ω).1 = 0 := (dP.liftKaehlerDifferential ω).2; rwa [← hy, Ideal.Quotient.factor_mk] at h2)
    change Ideal.Quotient.mk K p * (dP.liftKaehlerDifferential ω).1 = 0; rw [← hy, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_sup_right (Ideal.mul_mem_mul hp hyI)
  have h0 := congrArg (TensorProduct.lift (Submodule.liftQ M B hMker)) hdf; rw [map_zero, show (1 : P ⧸ M) = Submodule.Quotient.mk 1 from rfl, TensorProduct.lift.tmul, Submodule.liftQ_apply] at h0
  have h1 : (B 1 (KaehlerDifferential.D R P f)).1 = Ideal.Quotient.mk K f := (by dsimp [B]; rw [one_smul, Derivation.liftKaehlerDifferential_comp_D]; change Ideal.Quotient.mk K f - g (Ideal.Quotient.mk I f) = _; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, sub_zero])
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h1.symm.trans (congrArg Subtype.val h0))
theorem mem_span_sup_sq_of_tmul_D_eq_zero {π : R} (hπ : Irreducible π)
    (I : Ideal P) (hπI : algebraMap R P π ∈ I)
    [Algebra (ResidueField R) (P ⧸ I)] [IsScalarTower R (ResidueField R) (P ⧸ I)]
    [Algebra.FormallySmooth (ResidueField R) (P ⧸ I)]
    {f : P} (hf : f ∈ I)
    (hdf : (1 : P ⧸ I) ⊗ₜ[P] KaehlerDifferential.D R P f = 0) :
    f ∈ Ideal.span {algebraMap R P π} ⊔ I ^ 2 := by
  simpa only [pow_two] using mem_span_sup_mul_of_tmul_D_eq_zero hπ I I hπI le_rfl hf hdf
theorem mem_sq_of_mem_span_sup_sq_of_dense_sections {π : R} (hπ : Irreducible π)
    {J I : Ideal P} (hπI : algebraMap R P π ∈ I)
    (E₀ : Set (P →ₐ[R] R))
    (hJ : ∀ ψ ∈ E₀, ∀ x ∈ J, ψ x = 0)
    (hI : ∀ ψ ∈ E₀, ∀ x ∈ I, π ∣ ψ x)
    (hdense : ∀ x : P, (∀ ψ ∈ E₀, π ∣ ψ x) → x ∈ I)
    {f : P} (hfJ : f ∈ J) (hf : f ∈ Ideal.span {algebraMap R P π} ⊔ I ^ 2) :
    f ∈ I ^ 2 := by
  have _ := ‹IsDiscreteValuationRing R›; obtain ⟨a, ha, q, hq, rfl⟩ := Submodule.mem_sup.mp hf; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have huI : u ∈ I := hdense u fun ψ hψ ↦ by
    have hq2 : ∀ x ∈ I ^ 2, π ^ 2 ∣ ψ x := fun x hx ↦ by rw [pow_two] at hx; induction hx using Submodule.mul_induction_on' with | mem_mul_mem a ha b hb => rw [map_mul, pow_two]; exact mul_dvd_mul (hI ψ hψ a ha) (hI ψ hψ b hb) | add _ _ _ _ ha hb => rw [map_add]; exact dvd_add ha hb
    have h0 := hJ ψ hψ _ hfJ; simp only [map_add, map_mul, ψ.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h0
    exact (mul_dvd_mul_iff_right hπ.ne_zero).mp (by rw [← pow_two, eq_neg_of_add_eq_zero_left h0]; exact dvd_neg.mpr (hq2 q hq))
  exact Ideal.add_mem _ (pow_two I ▸ Ideal.mul_mem_mul huI hπI) hq
end CotangentVanishing
private theorem mem_span_repr {P ι₁ ι₂ : Type*} [CommRing P] [Fintype ι₁] [Fintype ι₂] (g : ι₁ → P) (h : ι₂ → P) {x : P} (hx : x ∈ Ideal.span (Set.range g ∪ Set.range h)) : ∃ (v : ι₁ → P) (w : ι₂ → P), x = ∑ i, v i * g i + ∑ l, w l * h l := by
  classical
  induction hx using Submodule.span_induction with
  | mem _ hy => exact hy.elim (fun ⟨i, hi⟩ ↦ ⟨Pi.single i 1, 0, by simp [← hi, Pi.single_apply]⟩) (fun ⟨l, hl⟩ ↦ ⟨0, Pi.single l 1, by simp [← hl, Pi.single_apply]⟩)
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ h1 h2 => exact let ⟨v₁, w₁, e1⟩ := h1; let ⟨v₂, w₂, e2⟩ := h2; ⟨v₁ + v₂, w₁ + w₂, by rw [e1, e2]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring⟩
  | smul c _ _ h1 => exact let ⟨v, w, e1⟩ := h1; ⟨c • v, c • w, by rw [e1]; simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]⟩
private theorem mem_span_sq_repr {P ι₁ ι₂ : Type*} [CommRing P] [Fintype ι₁] [Fintype ι₂] (g : ι₁ → P) (h : ι₂ → P) {z : P} (hz : z ∈ Ideal.span (Set.range g ∪ Set.range h) ^ 2) : ∃ (c : ι₁ → ι₁ → P) (q : ι₂ → P), z = ∑ i, ∑ j, c i j * (g i * g j) + ∑ l, q l * h l := by
  rw [pow_two] at hz; induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem _ hx _ hy =>
    obtain ⟨v₁, w₁, rfl⟩ := mem_span_repr g h hx; obtain ⟨v₂, w₂, rfl⟩ := mem_span_repr g h hy
    refine ⟨fun i j ↦ v₁ i * v₂ j, fun l ↦ w₁ l * (∑ j, v₂ j * g j + ∑ m, w₂ m * h m) + (∑ i, v₁ i * g i) * w₂ l, ?_⟩
    set X₀ := ∑ i, v₁ i * g i; set Y₀ := ∑ j, v₂ j * g j; set X₁ := ∑ l, w₁ l * h l; set Y₁ := ∑ m, w₂ m * h m
    have h1 : X₀ * Y₀ = ∑ i, ∑ j, v₁ i * v₂ j * (g i * g j) := (by dsimp only [X₀, Y₀]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have h2 : X₁ * (Y₀ + Y₁) + X₀ * Y₁ = ∑ l, (w₁ l * (Y₀ + Y₁) + X₀ * w₂ l) * h l := (by simp only [X₁, Y₁, add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [show (X₀ + X₁) * (Y₀ + Y₁) = X₀ * Y₀ + (X₁ * (Y₀ + Y₁) + X₀ * Y₁) by ring, h1, h2]
  | add _ _ _ _ h1 h2 => exact let ⟨c₁, q₁, e1⟩ := h1; let ⟨c₂, q₂, e2⟩ := h2; ⟨fun i j ↦ c₁ i j + c₂ i j, q₁ + q₂, by rw [e1, e2]; simp only [add_mul, Pi.add_apply, Finset.sum_add_distrib]; ring⟩
private theorem tmul_D_mul {R B T : Type*} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] [Algebra B T] (x y : B) :
    (1 : T) ⊗ₜ[B] KaehlerDifferential.D R B (x * y) = algebraMap B T x • ((1 : T) ⊗ₜ[B] KaehlerDifferential.D R B y) + algebraMap B T y • ((1 : T) ⊗ₜ[B] KaehlerDifferential.D R B x) := by
  rw [Derivation.leibniz, tmul_add, tmul_smul, tmul_smul, smul_tmul', smul_tmul', Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]; simp only [smul_tmul', smul_eq_mul, mul_one]
private theorem tmul_eq_zero_of_algEquiv {R P T M : Type*} [CommRing R] [CommRing P] [CommRing T] [AddCommGroup M] [Module P M] [Algebra R P] [Algebra R T] [Algebra P T] {K : Ideal P} (e : (P ⧸ K) ≃ₐ[R] T) (he : ∀ p, e (Ideal.Quotient.mk K p) = algebraMap P T p) {ω : M} (h : (1 : T) ⊗ₜ[P] ω = 0) : (1 : P ⧸ K) ⊗ₜ[P] ω = 0 := by
  let f : T →ₗ[P] P ⧸ K := { toFun := e.symm, map_add' := map_add e.symm, map_smul' := fun p t ↦ by rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← he p, map_mul, e.symm_apply_apply]; rfl }
  simpa [f] using congrArg (LinearMap.rTensor M f) h
private def mkPairLin {R M ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι₁] [Fintype ι₂] (u : ι₁ → M) (v : ι₂ → M) : ((ι₁ → R) × (ι₂ → R)) →ₗ[R] M :=
  { toFun := fun x ↦ ∑ j, x.1 j • u j + ∑ i, x.2 i • v i, map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp only [Prod.mk_add_mk, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    map_smul' := fun _ ⟨_, _⟩ ↦ by simp only [Prod.smul_mk, Pi.smul_apply, smul_add, Finset.smul_sum, smul_assoc, RingHom.id_apply] }
section KaehlerMaps
variable (R P A T : Type*) [CommRing R] [CommRing P] [CommRing A] [CommRing T] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] [Algebra A T] [Algebra P T] [IsScalarTower P A T]
private def tensorKaehlerMap : T ⊗[P] Ω[P⁄R] →ₗ[T] T ⊗[A] Ω[A⁄R] := (KaehlerDifferential.mapBaseChange R P A).baseChange T ∘ₗ (AlgebraTensorModule.cancelBaseChange P A T T Ω[P⁄R]).symm.toLinearMap
variable {R P A T}
private theorem tensorKaehlerMap_tmul_D (t : T) (p : P) : tensorKaehlerMap R P A T (t ⊗ₜ[P] KaehlerDifferential.D R P p) = t ⊗ₜ[A] KaehlerDifferential.D R A (algebraMap P A p) := by simp [tensorKaehlerMap]
private theorem tensorKaehlerMap_surjective (hq : Function.Surjective (algebraMap P A)) : Function.Surjective (tensorKaehlerMap R P A T) := (LinearMap.lTensor_surjective T (KaehlerDifferential.mapBaseChange_surjective R P A hq)).comp (AlgebraTensorModule.cancelBaseChange P A T T Ω[P⁄R]).symm.surjective
private theorem ker_tensorKaehlerMap (hq : Function.Surjective (algebraMap P A)) : LinearMap.ker (tensorKaehlerMap R P A T) = Submodule.span T { x | ∃ f ∈ RingHom.ker (algebraMap P A), x = (1 : T) ⊗ₜ[P] KaehlerDifferential.D R P f } := by
  let E : Algebra.Extension R A := { Ring := P, σ := Function.surjInv hq, algebraMap_σ := Function.surjInv_eq hq }; have hex : Function.Exact (E.cotangentComplex.baseChange T) (E.toKaehler.baseChange T) := lTensor_exact T E.exact_cotangentComplex_toKaehler E.toKaehler_surjective
  have hker : LinearMap.ker (tensorKaehlerMap R P A T) = LinearMap.range ((AlgebraTensorModule.cancelBaseChange P A T T Ω[P⁄R]).toLinearMap ∘ₗ E.cotangentComplex.baseChange T) := (by ext x; simp only [tensorKaehlerMap, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.mem_range]; rw [show E.toKaehler = KaehlerDifferential.mapBaseChange R P A from rfl] at hex; exact ⟨fun hx ↦ let ⟨y, hy⟩ := (hex _).mp hx; ⟨y, by rw [hy, LinearEquiv.apply_symm_apply]⟩, fun ⟨y, hy⟩ ↦ by rw [← hy, LinearEquiv.symm_apply_apply]; exact (hex _).mpr ⟨y, rfl⟩⟩)
  rw [hker]; refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨f, hf, h⟩ ↦ h ▸ ⟨(1 : T) ⊗ₜ[A] Algebra.Extension.Cotangent.mk ⟨f, hf⟩, by dsimp [E]; rw [Algebra.Extension.cotangentComplex_mk, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]⟩)
  rintro _ ⟨y, rfl⟩; induction y with
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | tmul t c => obtain ⟨⟨f, hf⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c; rw [show ((AlgebraTensorModule.cancelBaseChange P A T T Ω[P⁄R]).toLinearMap ∘ₗ E.cotangentComplex.baseChange T) (t ⊗ₜ[A] Algebra.Extension.Cotangent.mk ⟨f, hf⟩) = t • ((1 : T) ⊗ₜ[P] KaehlerDifferential.D R P f) by dsimp [E]; rw [Algebra.Extension.cotangentComplex_mk, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]; change t ⊗ₜ[P] KaehlerDifferential.D R P f = _; rw [smul_tmul', smul_eq_mul, mul_one]]; exact Submodule.smul_mem _ t (Submodule.subset_span ⟨f, hf, rfl⟩)
end KaehlerMaps
section ChangeBaseMaps
variable (P S T M : Type*) [CommRing P] [CommRing S] [CommRing T] [AddCommGroup M] [Module P M] [Algebra P S] [Algebra P T] [Algebra S T] [IsScalarTower P S T]
private def changeBase : S ⊗[P] M →ₗ[S] T ⊗[P] M := (AlgebraTensorModule.cancelBaseChange P S T T M).toLinearMap.restrictScalars S ∘ₗ TensorProduct.mk S T (S ⊗[P] M) 1
variable {P S T M}
private theorem changeBase_tmul (s : S) (m : M) : changeBase P S T M (s ⊗ₜ[P] m) = algebraMap S T s ⊗ₜ[P] m := by simp [changeBase, Algebra.smul_def]
private theorem changeBase_repr {ι : Type*} (b : Module.Basis ι P M) (x : S ⊗[P] M) (i : ι) : (b.baseChange T).repr (changeBase P S T M x) i = algebraMap S T ((b.baseChange S).repr x i) := by
  induction x with | add _ _ hx hy => simp [hx, hy] | tmul s m => rw [changeBase_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply P S T]
end ChangeBaseMaps
private theorem changeBase_tensorKaehlerMap {R P A S T : Type*} [CommRing R] [CommRing P] [CommRing A] [CommRing S] [CommRing T] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] [Algebra A S] [Algebra P S] [IsScalarTower P A S] [Algebra A T] [Algebra P T] [IsScalarTower P A T] [Algebra S T] [IsScalarTower A S T] [IsScalarTower P S T] (x : S ⊗[P] Ω[P⁄R]) :
    tensorKaehlerMap R P A T (changeBase P S T Ω[P⁄R] x) = changeBase A S T Ω[A⁄R] (tensorKaehlerMap R P A S x) := by
  induction x with | add _ _ hx hy => simp [hx, hy] | tmul s ω => simp [tensorKaehlerMap, changeBase, Algebra.smul_def]
private theorem algebraMap_det_ne_zero {P S k M : Type*} [CommRing P] [CommRing S] [Field k] [AddCommGroup M] [Module P M] [Algebra P S] [Algebra P k] [Algebra S k] [IsScalarTower P S k] {N : ℕ} (b : Module.Basis (Fin N) P M) (w : Fin N → S ⊗[P] M) (hli : LinearIndependent k fun β ↦ changeBase P S k M (w β)) :
    algebraMap S k (Matrix.of fun α β ↦ (b.baseChange S).repr (w β) α).det ≠ 0 := by
  intro h0; rw [RingHom.map_det] at h0; obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine hc0 (funext (Fintype.linearIndependent_iff.mp hli c ((b.baseChange k).equivFun.injective (funext fun α ↦ ?_))))
  have hα := congrFun hMc α; simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply] at hα
  rw [map_zero, Pi.zero_apply, map_sum, Finset.sum_apply, ← hα]; exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, changeBase_repr b, mul_comm]
private def equivOfDetUnit {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι] {N : ℕ} (b : Module.Basis (Fin N) R M) (e : ι ≃ Fin N) (v : ι → M) (hU : IsUnit (Matrix.of fun α β ↦ b.repr (v (e.symm β)) α).det) : (ι → R) ≃ₗ[R] M :=
  let M₀ : Matrix (Fin N) (Fin N) R := Matrix.of fun α β ↦ b.repr (v (e.symm β)) α
  have hL : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ hU; have hR : M₀ * M₀⁻¹ = 1 := Matrix.mul_nonsing_inv M₀ hU
  { toFun := fun c ↦ ∑ x, c x • v x, map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul], invFun := fun y x ↦ (M₀⁻¹.mulVec (b.equivFun y)) (e x)
    left_inv := fun c ↦ funext fun x ↦ by dsimp only; rw [show b.equivFun (∑ z, c z • v z) = M₀.mulVec (c ∘ e.symm) from funext fun α ↦ by rw [map_sum, Finset.sum_apply]; exact Fintype.sum_equiv e _ _ fun z ↦ by simp only [M₀, Matrix.of_apply, Function.comp_apply, map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, Equiv.symm_apply_apply, mul_comm], Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]; simp
    right_inv := fun y ↦ b.equivFun.injective <| funext fun α ↦ by dsimp only; rw [map_sum, Finset.sum_apply, show ∑ z, b.equivFun ((M₀⁻¹.mulVec (b.equivFun y)) (e z) • v z) α = (M₀.mulVec (M₀⁻¹.mulVec (b.equivFun y))) α from Fintype.sum_equiv e _ _ fun z ↦ by simp only [M₀, Matrix.of_apply, map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, Equiv.symm_apply_apply, mul_comm], Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] }
section AffineDefectDrop
variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
theorem finiteType_affineBlowup_of_fg {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (I : Ideal B) (a : B) [IsLocalization.Away a S] (hI : I.FG) :
    Algebra.FiniteType B (I.affineBlowup a S) := by
  classical
  obtain ⟨s, hs⟩ := hI
  refine ⟨⟨s.attach.image (fun x ↦ ⟨TauCeti.Localization.divBy (S := S) x.1 a,
    I.divBy_mem_affineBlowup (hs ▸ Ideal.subset_span x.2)⟩), ?_⟩⟩
  apply Subalgebra.map_injective (f := (I.affineBlowup a S).val) Subtype.val_injective
  have htop : Subalgebra.map (I.affineBlowup a S).val ⊤ = I.affineBlowup a S :=
    Subalgebra.ext fun x ↦ ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  rw [htop, AlgHom.map_adjoin]; conv_rhs => rw [I.affineBlowup_eq_adjoin_of_span_eq (S := S) (a := a) hs]
  congr 1; ext z; simp only [Finset.coe_image, Set.image_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists, Subalgebra.coe_val]
  exact ⟨fun ⟨b, hb, hz⟩ ↦ ⟨b, hb, hz⟩, fun ⟨b, hb, hz⟩ ↦ ⟨b, hb, hz⟩⟩
theorem fittingIdeal_le_span_mul_fittingIdeal_affineBlowup
    {π : R} (hπ : Irreducible π) (I : Ideal A) (hπI : algebraMap R A π ∈ I)
    [Algebra (ResidueField R) (A ⧸ I)] [IsScalarTower R (ResidueField R) (A ⧸ I)]
    [Algebra.Smooth (ResidueField R) (A ⧸ I)]
    [Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R])]
    (d : ℕ) (hd : d < Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]))
    (E₀ : Set (A →ₐ[R] R))
    (hE : ∀ ψ ∈ E₀, ∀ x ∈ I, π ∣ ψ x)
    (hdense : ∀ a : A, (∀ ψ ∈ E₀, π ∣ ψ a) → a ∈ I)
    (φ : A →ₐ[R] R) (hφ : φ ∈ E₀) :
    letI S := Localization.Away (algebraMap R A π)
    letI A' := I.affineBlowup (algebraMap R A π) S
    letI : Algebra A R := φ.toRingHom.toAlgebra
    letI : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    letI φ' : A' →ₐ[A] R :=
      I.affineBlowupLift (algebraMap R A π) S
        (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
          change φ x ∈ Ideal.span {φ (algebraMap R A π)}
          rw [φ.commutes, Ideal.mem_span_singleton]
          exact hE φ hφ x hx)
        (by
          change IsLeftRegular (φ (algebraMap R A π))
          rw [φ.commutes]
          exact mul_right_injective₀ hπ.ne_zero)
    letI : Algebra A' R := φ'.toRingHom.toAlgebra
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
    haveI : Algebra.FiniteType R A' :=
      Algebra.FiniteType.trans (R := R) (S := A) inferInstance
        (finiteType_affineBlowup_of_fg I _ (IsNoetherian.noetherian I))
    haveI : Module.Finite A Ω[A⁄R] := inferInstance
    haveI : Module.Finite R (TensorProduct A R Ω[A⁄R]) := inferInstance
    haveI : Module.Finite A' Ω[A'⁄R] := inferInstance
    haveI : Module.Finite R (TensorProduct A' R Ω[A'⁄R]) := inferInstance
    TauCeti.fittingIdeal R (TensorProduct A R Ω[A⁄R]) d ≤
      Ideal.span {π} * TauCeti.fittingIdeal R (TensorProduct A' R Ω[A'⁄R]) d := by
  classical
  let S := Localization.Away (algebraMap R A π); let A' := I.affineBlowup (algebraMap R A π) S; let : Algebra A R := φ.toRingHom.toAlgebra; have : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let φ' : A' →ₐ[A] R := I.affineBlowupLift (algebraMap R A π) S (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by change φ x ∈ Ideal.span {φ (algebraMap R A π)}; rw [φ.commutes, Ideal.mem_span_singleton]; exact hE φ hφ x hx) (by change IsLeftRegular (φ (algebraMap R A π)); rw [φ.commutes]; exact mul_right_injective₀ hπ.ne_zero)
  let : Algebra A' R := φ'.toRingHom.toAlgebra; have : IsScalarTower A A' R := IsScalarTower.of_algebraMap_eq fun a ↦ (φ'.commutes a).symm; have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A; have : Algebra.FiniteType R A' := Algebra.FiniteType.trans (R := R) (S := A) inferInstance (finiteType_affineBlowup_of_fg I _ (IsNoetherian.noetherian I))
  obtain ⟨N, qP, hqP⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R A›
  let P := MvPolynomial (Fin N) R; have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing R P; let J : Ideal P := RingHom.ker qP; let It : Ideal P := I.comap qP; let B := A ⧸ I; let k := ResidueField R
  have hJI : J ≤ It := fun x hx ↦ (by change qP x ∈ I; rw [RingHom.mem_ker.mp hx]; exact I.zero_mem); have hπIt : algebraMap R P π ∈ It := (by change qP _ ∈ I; rwa [qP.commutes])
  let : Algebra P A := qP.toRingHom.toAlgebra; have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun r ↦ (qP.commutes r).symm; let φP : P →ₐ[R] R := φ.comp qP; let : Algebra P R := φP.toRingHom.toAlgebra; have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let qB : P →ₐ[R] B := (Ideal.Quotient.mkₐ R I).comp qP; have hqB : Function.Surjective qB := Ideal.Quotient.mk_surjective.comp hqP; have : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun r ↦ (qB.commutes r).symm
  let φk : A →ₐ[R] k := (IsScalarTower.toAlgHom R R k).comp φ; have : IsScalarTower P A k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; let φB : B →ₐ[R] k := Ideal.Quotient.liftₐ I φk fun x hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr (hE φ hφ x hx)); have : Nontrivial B := φB.toRingHom.domain_nontrivial
  let eB : (P ⧸ It) ≃ₐ[R] B := (Ideal.quotientEquivAlgOfEq R (show RingHom.ker qB = It from Ideal.ext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem).symm).trans (Ideal.quotientKerAlgEquivOfSurjective hqB)
  have hCotVan : ∀ (M : Ideal P), It ≤ M → ∀ {f : P}, f ∈ It → (1 : P ⧸ M) ⊗ₜ[P] KaehlerDifferential.D R P f = 0 → f ∈ Ideal.span {algebraMap R P π} ⊔ M * It := fun M hIM f hf hdf ↦ by
    let : Algebra k (P ⧸ It) := (eB.symm.toRingHom.comp (algebraMap k B)).toAlgebra; have : IsScalarTower R k (P ⧸ It) := IsScalarTower.of_algebraMap_eq fun r ↦ by change algebraMap R (P ⧸ It) r = eB.symm (algebraMap k B (algebraMap R k r)); rw [← IsScalarTower.algebraMap_apply R k B, ← eB.symm.commutes]
    have : Algebra.FormallySmooth k (P ⧸ It) := Algebra.FormallySmooth.of_equiv { __ := eB.symm, commutes' := fun _ ↦ rfl }; exact mem_span_sup_mul_of_tmul_D_eq_zero hπ It M hπIt hIM hf hdf
  let bP0 := KaehlerDifferential.mvPolynomialBasis R (Fin N); let bPk := bP0.baseChange k; let bPB := bP0.baseChange B; let bPR := bP0.baseChange R; have : FiniteDimensional k (k ⊗[P] Ω[P⁄R]) := Module.Finite.of_basis bPk; let πk := tensorKaehlerMap R P A k
  let S₁ : Set (k ⊗[P] Ω[P⁄R]) := { x | ∃ f ∈ J, x = (1 : k) ⊗ₜ[P] KaehlerDifferential.D R P f }; let S₂ : Set (k ⊗[P] Ω[P⁄R]) := { x | ∃ x' ∈ It, x = (1 : k) ⊗ₜ[P] KaehlerDifferential.D R P x' }; let S₃ : Set (k ⊗[P] Ω[P⁄R]) := Set.range fun p : P ↦ (1 : k) ⊗ₜ[P] KaehlerDifferential.D R P p
  have hkerπk : LinearMap.ker πk = Submodule.span k S₁ := ker_tensorKaehlerMap hqP; have hspanS₃ : Submodule.span k S₃ = ⊤ := eq_top_iff.mpr <| bPk.span_eq ▸ Submodule.span_mono fun _ ⟨α, hα⟩ ↦ ⟨MvPolynomial.X α, by rw [← hα]; simp [bPk, bP0]; rfl⟩
  obtain ⟨b₁, hb₁S₁, _, hS₁b₁, hli₁⟩ := exists_linearIndepOn_id_extension (linearIndependent_empty k (k ⊗[P] Ω[P⁄R])) (Set.empty_subset S₁); obtain ⟨b₂, hb₂S₂, hb₁b₂, hS₂b₂, hli₂⟩ := exists_linearIndepOn_id_extension hli₁ (hb₁S₁.trans (show S₁ ⊆ S₂ from fun _ ⟨f, hf, h⟩ ↦ ⟨f, hJI hf, h⟩)); obtain ⟨b₃, hb₃S₃, hb₂b₃, hS₃b₃, hli₃⟩ := exists_linearIndepOn_id_extension hli₂ (hb₂S₂.trans (show S₂ ⊆ S₃ from fun _ ⟨x, _, h⟩ ↦ ⟨x, h.symm⟩))
  have hspanb₁ : Submodule.span k b₁ = LinearMap.ker πk := hkerπk.symm ▸ le_antisymm (Submodule.span_mono hb₁S₁) (Submodule.span_le.mpr hS₁b₁); have hspanb₂ : Submodule.span k b₂ = Submodule.span k S₂ := le_antisymm (Submodule.span_mono hb₂S₂) (Submodule.span_le.mpr hS₂b₂)
  let basis3 : Module.Basis b₃ k (k ⊗[P] Ω[P⁄R]) := Module.Basis.mk (v := fun x : b₃ ↦ x.1) hli₃ (by rw [Subtype.range_coe]; exact hspanS₃ ▸ Submodule.span_le.mpr hS₃b₃); have hb₃_fin : b₃.Finite := Set.finite_coe_iff.mp (Module.Finite.finite_basis basis3)
  let ιh := b₁; let ιg := (b₂ \ b₁ : Set (k ⊗[P] Ω[P⁄R])); let ιt := (b₃ \ b₂ : Set (k ⊗[P] Ω[P⁄R])); have : Fintype b₃ := hb₃_fin.fintype; have : Fintype ιh := (hb₃_fin.subset (hb₁b₂.trans hb₂b₃)).fintype; have : Fintype ιg := (hb₃_fin.subset (Set.sdiff_subset.trans hb₂b₃)).fintype; have : Fintype ιt := (hb₃_fin.subset Set.sdiff_subset).fintype
  choose h hhJ hhD using fun l : ιh ↦ hb₁S₁ l.2; choose g hgIt hgD using fun i : ιg ↦ hb₂S₂ i.2.1; choose t htD using fun j : ιt ↦ hb₃S₃ j.2.1; let m := Module.finrank B (B ⊗[A] Ω[A⁄R]); let bA := Module.finBasis B (B ⊗[A] Ω[A⁄R])
  have hdimA : Module.finrank k (k ⊗[A] Ω[A⁄R]) = m := (by let : Algebra B k := φB.toRingHom.toAlgebra; have : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; rw [Module.finrank_eq_card_basis ((bA.baseChange k).map (AlgebraTensorModule.cancelBaseChange A B k k Ω[A⁄R])), Fintype.card_fin]); have hdimV : Module.finrank k (k ⊗[P] Ω[P⁄R]) = N := (by rw [Module.finrank_eq_card_basis bPk, Fintype.card_fin]); have hcard3 : Fintype.card b₃ = N := (Module.finrank_eq_card_basis basis3).symm.trans hdimV
  have hcard1 : Fintype.card ιh = Module.finrank k (LinearMap.ker πk) := (by let v1 : ιh → LinearMap.ker πk := fun l ↦ ⟨l.1, hspanb₁ ▸ Submodule.subset_span l.2⟩; refine (Module.finrank_eq_card_basis (Module.Basis.mk (v := v1) (LinearIndependent.of_comp (LinearMap.ker πk).subtype hli₁) ?_)).symm; rw [← Submodule.map_le_map_iff_of_injective (LinearMap.ker πk).injective_subtype, Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp, show (LinearMap.ker πk).subtype ∘ v1 = Subtype.val from rfl, Subtype.range_coe, hspanb₁])
  have hrank : m + Fintype.card ιh = N := (by have := LinearMap.finrank_range_add_finrank_ker πk; rwa [LinearMap.range_eq_top.mpr (tensorKaehlerMap_surjective hqP), finrank_top, hdimA, hdimV, ← hcard1] at this)
  let eSplit : (ιh ⊕ ιg) ⊕ ιt ≃ b₃ := ((Equiv.Set.sumDiffSubset hb₁b₂).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumDiffSubset hb₂b₃); have hcard_tg : Fintype.card ιt + Fintype.card ιg = m := (by have h1 := Fintype.card_congr eSplit; simp only [Fintype.card_sum, hcard3] at h1; omega)
  let πB := tensorKaehlerMap R P A B; choose v hv using fun j : Fin m ↦ (tensorKaehlerMap_surjective (T := B) hqP (bA j) : ∃ x, πB x = bA j); let u : ιh → B ⊗[P] Ω[P⁄R] := fun l ↦ (1 : B) ⊗ₜ[P] KaehlerDifferential.D R P (h l)
  let eNm : ιh ⊕ Fin m ≃ Fin N := Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]; exact hrank); let MB : Matrix (Fin N) (Fin N) B := Matrix.of fun α β ↦ bPB.repr (Sum.elim u v (eNm.symm β)) α
  have hMB_det : φB MB.det ≠ 0 := by
    let : Algebra B k := φB.toRingHom.toAlgebra; have : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have : IsScalarTower P B k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; let bAk := (bA.baseChange k).map (AlgebraTensorModule.cancelBaseChange A B k k Ω[A⁄R])
    refine algebraMap_det_ne_zero (S := B) (k := k) bP0 (fun β ↦ Sum.elim u v (eNm.symm β)) (Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_)
    rw [← Fintype.sum_equiv eNm (fun x ↦ c (eNm x) • changeBase P B k Ω[P⁄R] (Sum.elim u v x)) _ (fun _ ↦ by simp; rfl), Fintype.sum_sum_type] at hc
    have hcR : ∀ j : Fin m, c (eNm (Sum.inr j)) = 0 := by
      have hA0 := congrArg πk hc; have hu0 : ∀ l : ιh, πk (changeBase P B k Ω[P⁄R] (u l)) = 0 := fun l ↦ by rw [changeBase_tensorKaehlerMap]; change changeBase A B k Ω[A⁄R] (πB (u l)) = 0; rw [show πB (u l) = 0 by rw [tensorKaehlerMap_tmul_D]; change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (qP (h l)) = 0; rw [RingHom.mem_ker.mp (hhJ l), map_zero, tmul_zero], map_zero]
      have hcbv : ∀ j : Fin m, πk (changeBase P B k Ω[P⁄R] (v j)) = bAk j := fun j ↦ by rw [changeBase_tensorKaehlerMap]; change changeBase A B k Ω[A⁄R] ((tensorKaehlerMap R (MvPolynomial (Fin N) R) A B) (v j)) = bAk j; rw [hv]; change (AlgebraTensorModule.cancelBaseChange A B k k Ω[A⁄R]) (1 ⊗ₜ[B] bA j) = _; rw [← Module.Basis.baseChange_apply]; rfl
      simp only [map_add, map_sum, LinearMap.map_smul, map_zero, Sum.elim_inl, Sum.elim_inr, hu0, hcbv, smul_zero, Finset.sum_const_zero, zero_add] at hA0; exact Fintype.linearIndependent_iff.mp bAk.linearIndependent _ hA0
    simp only [hcR, zero_smul, Finset.sum_const_zero, add_zero, Sum.elim_inl] at hc; have hcL : ∀ l : ιh, c (eNm (Sum.inl l)) = 0 := Fintype.linearIndependent_iff.mp hli₁ _ (by simpa [u, changeBase_tmul, ← hhD] using hc)
    intro β; obtain ⟨x, rfl⟩ := eNm.surjective β; cases x with | inl l => exact hcL l | inr j => exact hcR j
  obtain ⟨s₁, hs₁B⟩ := hqB MB.det; have hs₁_unit : IsUnit (φP s₁) := IsLocalRing.notMem_maximalIdeal.mp ((IsLocalRing.residue_eq_zero_iff _).not.mp (by change φB (qB s₁) ≠ 0; rwa [hs₁B]))
  have hs₁_sq : ∀ f ∈ J, ∃ c : ιh → P, s₁ * f - ∑ l, c l * h l ∈ It ^ 2 := fun f hfJ ↦ by
    let x : Fin N → B := fun α ↦ bPB.repr ((1 : B) ⊗ₜ[P] KaehlerDifferential.D R P f) α; let y : Fin N → B := MB.adjugate.mulVec x; have hMy : MB.mulVec y = MB.det • x := (by rw [show y = MB.adjugate.mulVec x from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec])
    have hrel : MB.det • ((1 : B) ⊗ₜ[P] KaehlerDifferential.D R P f) = ∑ l : ιh, y (eNm (Sum.inl l)) • u l + ∑ j : Fin m, y (eNm (Sum.inr j)) • v j := (by rw [show MB.det • ((1 : B) ⊗ₜ[P] KaehlerDifferential.D R P f) = ∑ β : Fin N, y β • Sum.elim u v (eNm.symm β) from bPB.equivFun.injective (funext fun α ↦ by have hα := congrFun hMy α; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, MB, Pi.smul_apply, smul_eq_mul, x] at hα; rw [map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Module.Basis.equivFun_apply, ← hα]; exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, mul_comm]), ← Fintype.sum_equiv eNm (fun z ↦ y (eNm z) • Sum.elim u v z) _ (fun _ ↦ by simp), Fintype.sum_sum_type]; simp)
    have hyR : ∀ j : Fin m, y (eNm (Sum.inr j)) = 0 := (by have h0 := congrArg πB hrel; have hf0 : πB ((1 : B) ⊗ₜ[P] KaehlerDifferential.D R P f) = 0 := (by rw [tensorKaehlerMap_tmul_D]; change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (qP f) = 0; rw [RingHom.mem_ker.mp hfJ, map_zero, tmul_zero]); have hu0 : ∀ l : ιh, πB (u l) = 0 := fun l ↦ (by rw [tensorKaehlerMap_tmul_D]; change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (qP (h l)) = 0; rw [RingHom.mem_ker.mp (hhJ l), map_zero, tmul_zero]); simp only [LinearMap.map_smul, map_add, map_sum, hf0, hu0, smul_zero, Finset.sum_const_zero, zero_add] at h0; exact Fintype.linearIndependent_iff.mp bA.linearIndependent _ (by simpa only [show ∀ j, πB (v j) = bA j from hv] using h0.symm))
    simp only [hyR, zero_smul, Finset.sum_const_zero, add_zero] at hrel; choose c hcB using fun l : ιh ↦ hqB (y (eNm (Sum.inl l))); refine ⟨c, ?_⟩
    set ft := s₁ * f - ∑ l, c l * h l; have hftJ : ft ∈ J := J.sub_mem (J.mul_mem_left _ hfJ) (J.sum_mem fun l _ ↦ J.mul_mem_left _ (hhJ l))
    have hdB : (1 : B) ⊗ₜ[P] KaehlerDifferential.D R P ft = 0 := (by have hmul : ∀ (p q : P), q ∈ It → (1 : B) ⊗ₜ[P] KaehlerDifferential.D R P (p * q) = qB p • ((1 : B) ⊗ₜ[P] KaehlerDifferential.D R P q) := fun p q hq ↦ (by rw [tmul_D_mul]; change qB p • _ + qB q • _ = _; rw [show qB q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_smul, add_zero]); simp only [ft, map_sub, map_sum, tmul_sub, tmul_sum, hmul s₁ f (hJI hfJ), fun l ↦ hmul (c l) (h l) (hJI (hhJ l)), hs₁B, hcB]; exact sub_eq_zero.mpr hrel)
    exact mem_sq_of_mem_span_sup_sq_of_dense_sections hπ hπIt ((fun ψ : A →ₐ[R] R ↦ ψ.comp qP) '' E₀) (by rintro _ ⟨ψ, _, rfl⟩ z hz; change ψ (qP z) = 0; rw [RingHom.mem_ker.mp hz, map_zero]) (by rintro _ ⟨ψ, hψ, rfl⟩ z hz; exact hE ψ hψ (qP z) hz) (fun z hz ↦ hdense (qP z) fun ψ hψ ↦ hz (ψ.comp qP) ⟨ψ, hψ, rfl⟩) hftJ (pow_two It ▸ hCotVan It le_rfl (hJI hftJ) (tmul_eq_zero_of_algEquiv eB (fun _ ↦ rfl) hdB))
  let g0 : Option ιg → P := Option.elim' (algebraMap R P π) g; let I₀ : Ideal P := Ideal.span (Set.range g0 ∪ Set.range h); have hI₀It : I₀ ≤ It := Ideal.span_le.mpr <| Set.union_subset (Set.range_subset_iff.mpr fun a ↦ by cases a with | none => exact hπIt | some i => exact hgIt i) (Set.range_subset_iff.mpr fun l ↦ hJI (hhJ l))
  let mP : Ideal P := RingHom.ker (φk.comp qP); have hItm : It ≤ mP := fun x hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr (hE φ hφ (qP x) hx))
  have hIt_le : It ≤ I₀ ⊔ mP * It := fun x hx ↦ by
    have hlift : ∀ z ∈ Submodule.span k b₂, ∃ y₀ ∈ I₀, z = (1 : k) ⊗ₜ[P] KaehlerDifferential.D R P y₀ := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem u hu => exact if hu1 : u ∈ b₁ then ⟨h ⟨u, hu1⟩, Ideal.subset_span (Or.inr ⟨⟨u, hu1⟩, rfl⟩), hhD ⟨u, hu1⟩⟩ else ⟨g ⟨u, hu, hu1⟩, Ideal.subset_span (Or.inl ⟨some ⟨u, hu, hu1⟩, rfl⟩), hgD ⟨u, hu, hu1⟩⟩
      | zero => exact ⟨0, I₀.zero_mem, by simp⟩
      | add _ _ _ _ h1 h2 => exact let ⟨y₁, hy₁, e1⟩ := h1; let ⟨y₂, hy₂, e2⟩ := h2; ⟨y₁ + y₂, I₀.add_mem hy₁ hy₂, by rw [map_add, tmul_add, e1, e2]⟩
      | smul c _ _ h1 => obtain ⟨y₀, hy₀, rfl⟩ := h1; obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c; exact ⟨algebraMap R P r * y₀, I₀.mul_mem_left _ hy₀, by rw [tmul_D_mul, Derivation.map_algebraMap, tmul_zero, smul_zero, add_zero]; change _ = (φk.comp qP) (algebraMap R P r) • _; rw [(φk.comp qP).commutes]; rfl⟩
    obtain ⟨y₀, hy₀, hy₀D⟩ := hlift _ (hspanb₂ ▸ Submodule.subset_span (show (1 : k) ⊗ₜ[P] KaehlerDifferential.D R P x ∈ S₂ from ⟨x, hx, rfl⟩))
    have hqk : Function.Surjective (φk.comp qP) := fun z ↦ let ⟨r, hr⟩ := IsLocalRing.residue_surjective z; ⟨algebraMap R P r, by rw [(φk.comp qP).commutes]; exact hr⟩
    have hyK := hCotVan mP hItm (It.sub_mem hx (hI₀It hy₀)) (tmul_eq_zero_of_algEquiv (Ideal.quotientKerAlgEquivOfSurjective hqk) (fun _ ↦ rfl) (by rw [map_sub, tmul_sub, ← hy₀D, sub_self]))
    rw [show x = y₀ + (x - y₀) by ring]; exact Submodule.add_mem _ (Submodule.mem_sup_left hy₀) ((sup_le_sup_right ((Ideal.span_singleton_le_iff_mem I₀).mpr (Ideal.subset_span (Or.inl ⟨none, rfl⟩))) (mP * It) : _ ≤ _) hyK)
  let Ksub : Submodule P It := Submodule.comap It.subtype I₀
  have hleQ : (⊤ : Submodule P (It ⧸ Ksub)) ≤ mP • ⊤ := fun z _ ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z; obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hIt_le hx)
    have hEqQ : Submodule.Quotient.mk (p := Ksub) ⟨a + b, hx⟩ = Submodule.Quotient.mk ⟨b, Ideal.mul_le_right hb⟩ := (by rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]; simpa [Ksub] using ha)
    have hmul_mem : ∀ w, (hw : w ∈ mP * It) → Submodule.Quotient.mk (p := Ksub) ⟨w, Ideal.mul_le_right hw⟩ ∈ mP • (⊤ : Submodule P (It ⧸ Ksub)) := fun w hw ↦ by induction hw using Submodule.mul_induction_on' with | mem_mul_mem m hm x' hx' => exact show m • Submodule.Quotient.mk (p := Ksub) ⟨x', hx'⟩ ∈ _ from Submodule.smul_mem_smul hm Submodule.mem_top | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    rw [Submodule.mkQ_apply, hEqQ]; exact hmul_mem b hb
  obtain ⟨s₂, hs₂m, hs₂0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul mP _ (Module.Finite.iff_fg.mp inferInstance) hleQ
  have hs₂_unit : IsUnit (φP s₂) := IsLocalRing.notMem_maximalIdeal.mp ((IsLocalRing.residue_eq_zero_iff _).not.mp <| by have h1 : (φk.comp qP) (s₂ - 1) = 0 := hs₂m; rw [map_sub, map_one, sub_eq_zero] at h1; change (φk.comp qP) s₂ ≠ 0; rw [h1]; exact one_ne_zero); have hs₂_mul : ∀ x ∈ It, s₂ * x ∈ I₀ := fun x hx ↦ (Submodule.Quotient.mk_eq_zero Ksub).mp (hs₂0 (Submodule.Quotient.mk ⟨x, hx⟩) Submodule.mem_top)
  let ι := (ιh ⊕ ιg) ⊕ ιt; let eι : ι ≃ Fin N := eSplit.trans (Fintype.equivOfCardEq (by rw [hcard3, Fintype.card_fin])); let eVec : ι → R ⊗[P] Ω[P⁄R] := Sum.elim (Sum.elim (fun l ↦ (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (h l)) (fun i ↦ (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g i))) (fun j ↦ (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (t j))
  have hMR_det : IsUnit (Matrix.of fun α β ↦ bPR.repr (eVec (eι.symm β)) α).det := IsLocalRing.notMem_maximalIdeal.mp <| (IsLocalRing.residue_eq_zero_iff _).not.mp <| algebraMap_det_ne_zero (S := R) (k := k) bP0 (fun β ↦ eVec (eι.symm β)) <| by
    have hcb : ∀ x : ι, changeBase P R k Ω[P⁄R] (eVec x) = (eSplit x).1 := fun x ↦ match x with
      | Sum.inl (Sum.inl l) => by change changeBase P R k Ω[P⁄R] ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (h l)) = l.1; rw [changeBase_tmul, map_one]; exact (hhD l).symm
      | Sum.inl (Sum.inr i) => by change changeBase P R k Ω[P⁄R] ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g i)) = i.1; rw [changeBase_tmul, map_one]; exact (hgD i).symm
      | Sum.inr j => by change changeBase P R k Ω[P⁄R] ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (t j)) = j.1; rw [changeBase_tmul, map_one]; exact htD j
    convert hli₃.comp (eSplit ∘ eι.symm) (eSplit.injective.comp eι.symm.injective) using 1; ext β; exact hcb (eι.symm β)
  let eR : (ι → R) ≃ₗ[R] (R ⊗[P] Ω[P⁄R]) := equivOfDetUnit bPR eι eVec hMR_det; have hπ_divBy : ∀ (a : A) (ha : a ∈ I), algebraMap R A' π * ⟨TauCeti.Localization.divBy a (algebraMap R A π), I.divBy_mem_affineBlowup ha⟩ = algebraMap A A' a := fun a ha ↦ Subtype.ext (by simp [IsScalarTower.algebraMap_apply R A S])
  let g' : ιg → A' := fun i ↦ ⟨TauCeti.Localization.divBy (qP (g i)) (algebraMap R A π), I.divBy_mem_affineBlowup (hgIt i)⟩; let g0' : Option ιg → A' := Option.elim' 1 g'
  have hπg0' : ∀ a : Option ιg, algebraMap R A' π * g0' a = algebraMap A A' (qP (g0 a)) := fun a ↦ by cases a with | none => simp only [g0', g0, Option.elim'_none, mul_one, IsScalarTower.algebraMap_apply R A A']; rw [qP.commutes] | some i => exact hπ_divBy (qP (g i)) (hgIt i)
  have hφg0' : ∀ a : Option ιg, π * φ' (g0' a) = φP (g0 a) := fun a ↦ by have := congrArg φ' (hπg0' a); rw [map_mul, IsScalarTower.algebraMap_apply R A A', φ'.commutes, φ'.commutes] at this; change φ (algebraMap R A π) * φ' (g0' a) = φ (qP (g0 a)) at this; rwa [φ.commutes] at this
  have hDg' : ∀ i : ιg, KaehlerDifferential.D R A' (algebraMap A A' (qP (g i))) = π • KaehlerDifferential.D R A' (g' i) := fun i ↦ by have hπi := hπg0' (some i); dsimp only [g0', g0, Option.elim'_some] at hπi; rw [← hπi, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, algebraMap_smul]
  let p := mkPairLin (R := R) (fun j : ιt ↦ (1 : R) ⊗ₜ[A] KaehlerDifferential.D R A (qP (t j))) (fun i : ιg ↦ (1 : R) ⊗ₜ[A] KaehlerDifferential.D R A (qP (g i))); let p' := mkPairLin (R := R) (fun j : ιt ↦ (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (algebraMap A A' (qP (t j)))) (fun i : ιg ↦ (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g' i))
  have hπtmul : ∀ w : A', (1 : R) ⊗ₜ[A'] (π • KaehlerDifferential.D R A' w) = π • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' w) := fun w ↦ by rw [← algebraMap_smul A' π, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]; change φ' (algebraMap R A' π) ⊗ₜ[A'] _ = _; rw [IsScalarTower.algebraMap_apply R A A', φ'.commutes]; change φ (algebraMap R A π) ⊗ₜ[A'] _ = _; rw [φ.commutes, smul_tmul', smul_eq_mul, mul_one]; rfl
  have hp_surj : Function.Surjective p := fun z ↦ by
    obtain ⟨y, rfl⟩ := tensorKaehlerMap_surjective (T := R) hqP z; let c := eR.symm y; refine ⟨(fun j ↦ c (Sum.inr j), fun i ↦ c (Sum.inl (Sum.inr i))), ?_⟩
    conv_rhs => rw [← eR.apply_symm_apply y]; change tensorKaehlerMap R P A R (∑ x : ι, c x • eVec x)
    rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]; have hh0 : ∀ l : ιh, tensorKaehlerMap R P A R (eVec (Sum.inl (Sum.inl l))) = 0 := fun l ↦ by simp only [eVec, Sum.elim_inl, tensorKaehlerMap_tmul_D]; change (1 : R) ⊗ₜ[A] KaehlerDifferential.D R A (qP (h l)) = 0; rw [RingHom.mem_ker.mp (hhJ l), map_zero, tmul_zero]
    simp only [LinearMap.map_smul, hh0, smul_zero, Finset.sum_const_zero, zero_add]; simp only [eVec, Sum.elim_inl, Sum.elim_inr, tensorKaehlerMap_tmul_D]; exact add_comm _ _
  have hp'_surj : Function.Surjective p' := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hD_mem : ∀ w : A', (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' w ∈ LinearMap.range p' := by
      have hA_mem : ∀ a : A, (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (algebraMap A A' a) ∈ LinearMap.range p' := fun a ↦ by obtain ⟨v, hv⟩ := hp_surj ((1 : R) ⊗ₜ[A] KaehlerDifferential.D R A a); have hmap := congrArg (tensorKaehlerMap R A A' R) hv; simp only [p, mkPairLin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, LinearMap.map_smul, tensorKaehlerMap_tmul_D, hDg', hπtmul, smul_smul] at hmap; exact ⟨(v.1, fun i ↦ v.2 i * π), by simpa [p', mkPairLin] using hmap⟩
      rintro ⟨w, hw⟩; have hsub : ∀ z ∈ Algebra.adjoin A ((fun i ↦ TauCeti.Localization.divBy (S := S) i (algebraMap R A π)) '' (I : Set A)), z ∈ A' := fun _ hz ↦ by change _ ∈ I.affineBlowup _ S; rwa [Ideal.affineBlowup_def]
      refine Algebra.adjoin_induction (p := fun w hw ↦ (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' ⟨w, hsub w hw⟩ ∈ LinearMap.range p') ?_ hA_mem (fun x y hx hy h1 h2 ↦ by rw [show (⟨x + y, hsub _ (add_mem hx hy)⟩ : A') = ⟨x, hsub x hx⟩ + ⟨y, hsub y hy⟩ from Subtype.ext rfl, map_add, tmul_add]; exact add_mem h1 h2) (fun x y hx hy h1 h2 ↦ by rw [show (⟨x * y, hsub _ (mul_mem hx hy)⟩ : A') = ⟨x, hsub x hx⟩ * ⟨y, hsub y hy⟩ from Subtype.ext rfl, tmul_D_mul]; exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)) (by rwa [← Ideal.affineBlowup_def])
      rintro _ ⟨a, haI, rfl⟩; obtain ⟨xt, rfl⟩ := hqP a; obtain ⟨v₀, w₀, hEq⟩ := mem_span_repr g0 h (hs₂_mul xt haI)
      have hA'_eq : algebraMap A A' (qP s₂) * ⟨TauCeti.Localization.divBy (qP xt) (algebraMap R A π), I.divBy_mem_affineBlowup haI⟩ = ∑ a : Option ιg, algebraMap A A' (qP (v₀ a)) * g0' a := (by apply (show IsRegular (algebraMap R A' π) by rw [IsScalarTower.algebraMap_apply R A A']; exact Ideal.isRegular_algebraMap_affineBlowup).left; dsimp only; rw [mul_left_comm, hπ_divBy (qP xt) haI, ← map_mul, Finset.mul_sum]; have hqEq := congrArg qP hEq; simp only [map_add, map_mul, map_sum, fun l ↦ RingHom.mem_ker.mp (hhJ l), mul_zero, Finset.sum_const_zero, add_zero] at hqEq; rw [hqEq, map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_left_comm, hπg0' a, map_mul])
      have hD := congrArg (fun z : A' ↦ (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' z) hA'_eq; simp only [tmul_D_mul, map_sum, tmul_sum, show ∀ z : A', algebraMap A' R z = φ' z from fun _ ↦ rfl, φ'.commutes] at hD
      have hg0'_mem : ∀ a : Option ιg, (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g0' a) ∈ LinearMap.range p' := fun a ↦ by cases a with | none => simp [g0'] | some i => exact ⟨(0, Pi.single i 1), by simp [p', mkPairLin, g0', Pi.single_apply]⟩
      have hunit : φP s₂ • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' ⟨TauCeti.Localization.divBy (qP xt) (algebraMap R A π), I.divBy_mem_affineBlowup haI⟩) ∈ LinearMap.range p' := (by change algebraMap A R (qP s₂) • _ ∈ _; rw [eq_sub_of_add_eq hD]; exact sub_mem (Submodule.sum_mem _ fun a _ ↦ add_mem (Submodule.smul_mem _ _ (hg0'_mem a)) (Submodule.smul_mem _ _ (hA_mem _))) (Submodule.smul_mem _ _ (hA_mem _)))
      simpa [smul_smul, hs₂_unit.unit.inv_mul] using Submodule.smul_mem _ (↑hs₂_unit.unit⁻¹ : R) hunit
    have hall : ∀ z : R ⊗[A'] Ω[A'⁄R], z ∈ LinearMap.range p' := fun z ↦ by
      induction z with | add _ _ h1 h2 => exact add_mem h1 h2 | tmul r ω =>
        have hω : ω ∈ Submodule.span A' (Set.range (KaehlerDifferential.D R A')) := (by rw [KaehlerDifferential.span_range_derivation]; trivial)
        induction hω using Submodule.span_induction with | mem _ h => obtain ⟨w, rfl⟩ := h; rw [show r ⊗ₜ[A'] KaehlerDifferential.D R A' w = r • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' w) by rw [smul_tmul', smul_eq_mul, mul_one]]; exact Submodule.smul_mem _ r (hD_mem w) | zero => simp | add _ _ _ _ h1 h2 => rw [tmul_add]; exact add_mem h1 h2 | smul a' _ _ h1 => rw [tmul_smul, smul_tmul', Algebra.smul_def, ← smul_eq_mul, ← smul_tmul']; exact Submodule.smul_mem _ (φ' a') h1
    exact fun z _ ↦ hall z
  let D₁ : ((ιt → R) × (ιg → R)) →ₗ[R] ((ιt → R) × (ιg → R)) := { toFun := fun v ↦ (π • v.1, v.2), map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp [mul_add], map_smul' := fun _ ⟨_, _⟩ ↦ by ext <;> simp [smul_eq_mul, mul_left_comm] }
  have hker_le : LinearMap.ker p ≤ (LinearMap.ker p').map (π • D₁) := fun ⟨a, b⟩ hab ↦ by
    have hη_ker : eR (Sum.elim (Sum.elim 0 b) a) ∈ LinearMap.ker (tensorKaehlerMap R P A R) := (by rw [LinearMap.mem_ker]; change tensorKaehlerMap R P A R (∑ x : ι, _) = 0; rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, map_zero, Finset.sum_const_zero, zero_add, LinearMap.map_smul, eVec, tensorKaehlerMap_tmul_D]; rw [add_comm]; exact hab); rw [ker_tensorKaehlerMap hqP] at hη_ker
    have hex_f : ∀ η ∈ Submodule.span R { x | ∃ f ∈ RingHom.ker (algebraMap P A), x = (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P f }, ∃ f ∈ J, η = (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P f := fun η hη ↦ by induction hη using Submodule.span_induction with | mem _ h => exact h | zero => exact ⟨0, J.zero_mem, by simp⟩ | add _ _ _ _ h1 h2 => exact let ⟨f₁, hf₁, e1⟩ := h1; let ⟨f₂, hf₂, e2⟩ := h2; ⟨f₁ + f₂, J.add_mem hf₁ hf₂, by rw [map_add, tmul_add, e1, e2]⟩ | smul r _ _ h1 => obtain ⟨f, hf, e1⟩ := h1; exact ⟨algebraMap R P r * f, J.mul_mem_left _ hf, by rw [tmul_D_mul, Derivation.map_algebraMap, tmul_zero, smul_zero, add_zero, ← e1]; change _ = φP (algebraMap R P r) • _; rw [φP.commutes]; rfl⟩
    obtain ⟨f, hfJ, hfD⟩ := hex_f _ hη_ker; obtain ⟨c, hcIt⟩ := hs₁_sq f hfJ; set ft := s₁ * f - ∑ l, c l * h l; have hftJ : ft ∈ J := J.sub_mem (J.mul_mem_left _ hfJ) (J.sum_mem fun l _ ↦ J.mul_mem_left _ (hhJ l))
    have hs₂_sq : ∀ w ∈ It ^ 2, s₂ ^ 2 * w ∈ I₀ ^ 2 := fun w hw ↦ by rw [pow_two] at hw ⊢; induction hw using Submodule.mul_induction_on' with | mem_mul_mem x hx y hy => rw [show s₂ ^ 2 * (x * y) = (s₂ * x) * (s₂ * y) by ring]; exact Ideal.mul_mem_mul (hs₂_mul x hx) (hs₂_mul y hy) | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    obtain ⟨p₂, q, hExp⟩ := mem_span_sq_repr g0 h (hs₂_sq ft hcIt); set f₀ := ∑ i : Option ιg, ∑ k' : Option ιg, p₂ i k' * (g0 i * g0 k'); have hf₀J : f₀ ∈ J := (by rw [show f₀ = s₂ ^ 2 * ft - ∑ l, q l * h l by rw [hExp]; ring]; exact J.sub_mem (J.mul_mem_left _ hftJ) (J.sum_mem fun l _ ↦ J.mul_mem_left _ (hhJ l)))
    let F' : A' := ∑ i : Option ιg, ∑ k' : Option ιg, algebraMap A A' (qP (p₂ i k')) * (g0' i * g0' k'); have hF'0 : F' = 0 := (by apply (show IsRegular (algebraMap R A' π ^ 2) by rw [IsScalarTower.algebraMap_apply R A A']; exact Ideal.isRegular_algebraMap_affineBlowup.pow 2).left; dsimp only; rw [mul_zero, show algebraMap R A' π ^ 2 * F' = algebraMap A A' (qP f₀) by simp only [F', f₀, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k' _ ↦ by rw [map_mul, map_mul, map_mul, map_mul, ← hπg0' i, ← hπg0' k']; ring, RingHom.mem_ker.mp hf₀J, map_zero])
    let Y : R ⊗[P] Ω[P⁄R] := ∑ i : Option ιg, ∑ k' : Option ιg, (φ' (g0' i) * φ' (g0' k')) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (p₂ i k')); let z : Option ιg → R := fun i ↦ ∑ k', (φP (p₂ i k') + φP (p₂ k' i)) * φ' (g0' k')
    have hDf₀_eq1 : (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P f₀ = π ^ 2 • Y + ∑ i : ιg, (π * z (some i)) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g i)) := by
      have hDgg : ∀ (x : P) (i k' : Option ιg), (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (x * (g0 i * g0 k')) = (π ^ 2 * (φ' (g0' i) * φ' (g0' k'))) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P x) + (π * (φP x * φ' (g0' k'))) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g0 i)) + (π * (φP x * φ' (g0' i))) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g0 k')) := fun x i k' ↦ by rw [tmul_D_mul, tmul_D_mul]; change φP x • (φP (g0 i) • _ + φP (g0 k') • _) + φP (g0 i * g0 k') • _ = _; rw [smul_add, smul_smul, smul_smul, map_mul, ← hφg0' i, ← hφg0' k', show π * φ' (g0' i) * (π * φ' (g0' k')) = π ^ 2 * (φ' (g0' i) * φ' (g0' k')) by ring, show φP x * (π * φ' (g0' k')) = π * (φP x * φ' (g0' k')) by ring, show φP x * (π * φ' (g0' i)) = π * (φP x * φ' (g0' i)) by ring]; abel
      rw [show ∑ i : ιg, (π * z (some i)) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g i)) = ∑ i : Option ιg, (π * z i) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g0 i)) by rw [Fintype.sum_option]; simp [g0]]; simp only [f₀, Y, z, map_sum, tmul_sum, hDgg, Finset.smul_sum, smul_smul, add_mul, mul_add, add_smul, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_smul]; rw [Finset.sum_comm (s := Finset.univ) (f := fun i k' : Option ιg ↦ (π * (φP (p₂ i k') * φ' (g0' i))) • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (g0 k')))]; abel
    let Φ' := (tensorKaehlerMap R A A' R).comp (tensorKaehlerMap R P A R); have hΦ'_D : ∀ x : P, Φ' ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P x) = (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (algebraMap A A' (qP x)) := fun x ↦ by simp [Φ', tensorKaehlerMap_tmul_D]; rfl
    have hDF'_eq : Φ' Y + ∑ i : ιg, z (some i) • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g' i)) = 0 := (by have h0 := congrArg (fun w : A' ↦ (1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' w) hF'0; simp only [F', map_zero, tmul_zero, map_sum, tmul_sum, tmul_D_mul, smul_add, smul_smul, map_mul, show ∀ w : A', algebraMap A' R w = φ' w from fun _ ↦ rfl, φ'.commutes, show ∀ p : P, algebraMap A R (qP p) = φP p from fun _ ↦ rfl, Finset.sum_add_distrib] at h0; rw [← h0, show ∑ i : ιg, z (some i) • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g' i)) = ∑ i : Option ιg, z i • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g0' i)) by rw [Fintype.sum_option]; simp [g0']]; simp only [Y, z, map_sum, LinearMap.map_smul, hΦ'_D, add_mul, add_smul, Finset.sum_add_distrib, Finset.sum_smul]; rw [Finset.sum_comm (s := Finset.univ) (f := fun i k' : Option ιg ↦ (φP (p₂ k' i) * φ' (g0' k')) • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g0' i)))]; abel)
    let cY := eR.symm Y; let α : ιt → R := fun j ↦ cY (Sum.inr j); let β : ιg → R := fun i ↦ cY (Sum.inl (Sum.inr i))
    have hw_ker : (α, fun i ↦ π * β i + z (some i)) ∈ LinearMap.ker p' := by
      rw [LinearMap.mem_ker]; have hΦY : Φ' Y = ∑ j : ιt, α j • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (algebraMap A A' (qP (t j)))) + ∑ i : ιg, (π * β i) • ((1 : R) ⊗ₜ[A'] KaehlerDifferential.D R A' (g' i)) := by
        conv_lhs => rw [← eR.apply_symm_apply Y]; change Φ' (∑ x : ι, cY x • eVec x)
        rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [LinearMap.map_smul, eVec, Sum.elim_inl, Sum.elim_inr, hΦ'_D, fun l ↦ show algebraMap A A' (qP (h l)) = 0 by rw [RingHom.mem_ker.mp (hhJ l), map_zero], map_zero, tmul_zero, smul_zero, Finset.sum_const_zero, zero_add]; rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hDg', hπtmul, smul_smul, mul_comm]
      simpa only [p', mkPairLin, LinearMap.coe_mk, AddHom.coe_mk, add_smul, Finset.sum_add_distrib, ← add_assoc, ← hΦY] using hDF'_eq
    let uUnit : Rˣ := (hs₂_unit.pow 2).mul hs₁_unit |>.unit
    have hDf₀_eq2 : (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P f₀ = eR (Sum.elim (Sum.elim (fun l ↦ -φP (s₂ ^ 2 * c l + q l)) (fun i ↦ (uUnit : R) * b i)) (fun j ↦ (uUnit : R) * a j)) := (by
      have hf₀_expr : f₀ = (s₂ ^ 2 * s₁) * f - ∑ l, (s₂ ^ 2 * c l + q l) * h l := (by rw [show f₀ = s₂ ^ 2 * ft - ∑ l, q l * h l by rw [hExp]; ring, show s₂ ^ 2 * ft = (s₂ ^ 2 * s₁) * f - ∑ l, (s₂ ^ 2 * c l) * h l by simp only [ft, mul_sub, Finset.mul_sum, mul_assoc], sub_sub, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hDkill : ∀ (p₁ p₂ : P), p₂ ∈ J → (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P (p₁ * p₂) = φP p₁ • ((1 : R) ⊗ₜ[P] KaehlerDifferential.D R P p₂) := fun p₁ p₂ hp₂ ↦ by rw [tmul_D_mul]; change φP p₁ • _ + φ (qP p₂) • _ = _; rw [RingHom.mem_ker.mp hp₂, map_zero, zero_smul, add_zero]
      rw [hf₀_expr, map_sub, map_sum, tmul_sub, tmul_sum, hDkill _ f hfJ, ← hfD, show φP (s₂ ^ 2 * s₁) = (uUnit : R) by simp [uUnit]]; simp only [fun l ↦ hDkill (s₂ ^ 2 * c l + q l) (h l) (hhJ l)]; change (uUnit : R) • (∑ x : ι, _) - _ = ∑ x : ι, _; rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [eVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, smul_add, Finset.smul_sum, smul_smul, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]; abel)
    have hDf₀_eq1' : (1 : R) ⊗ₜ[P] KaehlerDifferential.D R P f₀ = eR (Sum.elim (Sum.elim (fun l ↦ π ^ 2 * cY (Sum.inl (Sum.inl l))) (fun i ↦ π * (π * β i + z (some i)))) (fun j ↦ π ^ 2 * α j)) := by
      rw [hDf₀_eq1]; conv_lhs => rw [← eR.apply_symm_apply Y]
      change π ^ 2 • (∑ x : ι, cY x • eVec x) + _ = ∑ x : ι, _; rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [eVec, Sum.elim_inl, Sum.elim_inr, smul_add, Finset.smul_sum, smul_smul, mul_add, add_smul, Finset.sum_add_distrib, show ∀ i : ιg, π * (π * β i) = π ^ 2 * β i from fun _ ↦ by ring]; abel
    have hcoords := eR.injective (hDf₀_eq2.symm.trans hDf₀_eq1'); refine Submodule.mem_map.mpr ⟨(↑uUnit⁻¹ : R) • (α, fun i ↦ π * β i + z (some i)), Submodule.smul_mem _ _ hw_ker, ?_⟩
    ext j
    · have hj := congrFun hcoords (Sum.inr j); simp only [Sum.elim_inr] at hj; change π * (π * ((↑uUnit⁻¹ : R) * α j)) = a j; rw [show π * (π * ((↑uUnit⁻¹ : R) * α j)) = (↑uUnit⁻¹ : R) * (π ^ 2 * α j) by ring, ← hj, ← mul_assoc, uUnit.inv_mul, one_mul]
    · have hi := congrFun hcoords (Sum.inl (Sum.inr j)); simp only [Sum.elim_inl, Sum.elim_inr] at hi; change π * ((↑uUnit⁻¹ : R) * (π * β j + z (some j))) = b j; rw [show π * ((↑uUnit⁻¹ : R) * (π * β j + z (some j))) = (↑uUnit⁻¹ : R) * (π * (π * β j + z (some j))) by ring, ← hi, ← mul_assoc, uUnit.inv_mul, one_mul]
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hp_surj, TauCeti.fittingIdeal_eq_minorsIdeal_ker hp'_surj, show Module.finrank R ((ιt → R) × (ιg → R)) = m by rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard_tg]]
  exact (minorsIdeal_le_pow_mul_of_le_map_smul π D₁ hker_le (m - d)).trans (Ideal.mul_mono_left (Ideal.span_singleton_pow π (m - d) ▸ Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hd)))
private theorem length_quotient_lt_of_le_span_mul {π : R} (hπ : Irreducible π) {F F' : Ideal R} (hle : F ≤ Ideal.span {π} * F') (hfin : Module.length R (R ⧸ F) ≠ ⊤) : Module.length R (R ⧸ F') < Module.length R (R ⧸ F) := by
  have hF0 : F ≠ ⊥ := fun h ↦ hfin <| h ▸ IsDiscreteValuationRing.length_eq_top_of_injective (Submodule.quotEquivOfEqBot ⊥ rfl).symm.injective; have hF'0 : F' ≠ ⊥ := fun h ↦ hF0 (le_bot_iff.mp (hle.trans (by simp [h])))
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hF0 hπ; obtain ⟨n', hn'⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hF'0 hπ
  have hlt : n' < n := (by rw [hn, hn', Ideal.span_singleton_mul_span_singleton, ← pow_succ', Ideal.span_singleton_le_span_singleton, pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit] at hle; omega)
  rw [hn, hn', ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]; exact_mod_cast hlt
theorem length_fittingIdeal_affineBlowup_lt
    {π : R} (hπ : Irreducible π) (I : Ideal A) (hπI : algebraMap R A π ∈ I)
    [Algebra (ResidueField R) (A ⧸ I)] [IsScalarTower R (ResidueField R) (A ⧸ I)]
    [Algebra.Smooth (ResidueField R) (A ⧸ I)]
    [Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R])]
    (d : ℕ) (hd : d < Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]))
    (E₀ : Set (A →ₐ[R] R))
    (hE : ∀ ψ ∈ E₀, ∀ x ∈ I, π ∣ ψ x)
    (hdense : ∀ a : A, (∀ ψ ∈ E₀, π ∣ ψ a) → a ∈ I)
    (φ : A →ₐ[R] R) (hφ : φ ∈ E₀)
    (hpos : 0 < Module.length R (R ⧸
      (letI : Algebra A R := φ.toRingHom.toAlgebra
       haveI : Module.Finite A Ω[A⁄R] := inferInstance
       haveI : Module.Finite R (TensorProduct A R Ω[A⁄R]) := inferInstance
       TauCeti.fittingIdeal R (TensorProduct A R Ω[A⁄R]) d)))
    (hfin : Module.length R (R ⧸
      (letI : Algebra A R := φ.toRingHom.toAlgebra
       haveI : Module.Finite A Ω[A⁄R] := inferInstance
       haveI : Module.Finite R (TensorProduct A R Ω[A⁄R]) := inferInstance
       TauCeti.fittingIdeal R (TensorProduct A R Ω[A⁄R]) d)) ≠ ⊤) :
    letI S := Localization.Away (algebraMap R A π)
    letI A' := I.affineBlowup (algebraMap R A π) S
    letI : Algebra A R := φ.toRingHom.toAlgebra
    letI : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    letI φ' : A' →ₐ[A] R :=
      I.affineBlowupLift (algebraMap R A π) S
        (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
          change φ x ∈ Ideal.span {φ (algebraMap R A π)}
          rw [φ.commutes, Ideal.mem_span_singleton]
          exact hE φ hφ x hx)
        (by
          change IsLeftRegular (φ (algebraMap R A π))
          rw [φ.commutes]
          exact mul_right_injective₀ hπ.ne_zero)
    letI : Algebra A' R := φ'.toRingHom.toAlgebra
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
    haveI : Algebra.FiniteType R A' :=
      Algebra.FiniteType.trans (R := R) (S := A) inferInstance
        (finiteType_affineBlowup_of_fg I _ (IsNoetherian.noetherian I))
    haveI : Module.Finite A Ω[A⁄R] := inferInstance
    haveI : Module.Finite R (TensorProduct A R Ω[A⁄R]) := inferInstance
    haveI : Module.Finite A' Ω[A'⁄R] := inferInstance
    haveI : Module.Finite R (TensorProduct A' R Ω[A'⁄R]) := inferInstance
    Module.length R (R ⧸ TauCeti.fittingIdeal R (TensorProduct A' R Ω[A'⁄R]) d) <
      Module.length R (R ⧸ TauCeti.fittingIdeal R (TensorProduct A R Ω[A⁄R]) d) := by
  have _ := hpos; exact length_quotient_lt_of_le_span_mul hπ (fittingIdeal_le_span_mul_fittingIdeal_affineBlowup hπ I hπI d hd E₀ hE hdense φ hφ) hfin
end AffineDefectDrop
end Lib.AlgebraicGeometry.Neron.Existence
