module

public import Lib.HilbertGalois.Carayol.CarayolAdelicAlg
public import Lib.HilbertGalois.Carayol.CarayolCMOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adelic `𝒪_B`-order `𝒪_{B,f}`, frame lattices `Λ_x`, and `B(𝔸_f) / 𝒪_{B,f}`

Constructs local and finite-adelic completions of `carayolOrder 𝒪 d ⊆ B`, `carayolAdelicTorsion`,
and rational frame lattices `carayolFrameLattice 𝒪 d x = {b ∈ B | b · x ∈ 𝒪_{B,f}}`. Proves
openness/compactness of `𝒪_{B,f}`, left `𝒪_B`-stability, right unit-invariance, commensurability,
and surjectivity of `carayolTorsionClass x` with kernel `Λ_x`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Local order `𝒪_{B, w} ⊆ B_w` generated over `New.LocInt w` by `carayolOrder 𝒪 d`. -/
def localCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) : Subring (carayolLocalAlg D (cmCompositum F d) w) :=
  Subring.closure
    (Set.range (algebraMap (New.LocField w) (carayolLocalAlg D (cmCompositum F d) w) ∘
        algebraMap (New.LocInt w) (New.LocField w)) ∪
      ((carayolEvalAtE D (cmCompositum F d) w).comp (carayolDiagEmbE D (cmCompositum F d)) ''
        (carayolOrder 𝒪 d : Set (carayolAlg D (cmCompositum F d)))))

/-- Adelic order `𝒪_{B,f} = {x ∈ B(𝔸_f) | ∀ w, x_w ∈ 𝒪_{B,w}}`. -/
def adelicCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    Subring (carayolAdelicAlg D (cmCompositum F d)) where
  carrier := {x | ∀ w, carayolEvalAtE D (cmCompositum F d) w x ∈ localCarayolOrder 𝒪 d w}
  mul_mem' hx hy w := by rw [map_mul]; exact Subring.mul_mem _ (hx w) (hy w)
  one_mem' w := by rw [map_one]; exact Subring.one_mem _
  add_mem' hx hy w := by rw [map_add]; exact Subring.add_mem _ (hx w) (hy w)
  zero_mem' w := by rw [map_zero]; exact Subring.zero_mem _
  neg_mem' hx w := by rw [map_neg]; exact Subring.neg_mem _ (hx w)

/-- Adelic unit group `𝒪_{B,f}ˣ ≤ B(𝔸_f)ˣ`. -/
def adelicCarayolOrderUnits {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    Subgroup (carayolAdelicUnits D (cmCompositum F d)) where
  carrier := {u | u.val ∈ adelicCarayolOrder 𝒪 d ∧ (u⁻¹ : _).val ∈ adelicCarayolOrder 𝒪 d}
  one_mem' := ⟨Subring.one_mem _, Subring.one_mem _⟩
  mul_mem' h₁ h₂ := ⟨Subring.mul_mem _ h₁.1 h₂.1, by
    simpa [mul_inv_rev] using Subring.mul_mem _ h₂.2 h₁.2⟩
  inv_mem' h := ⟨h.2, by simpa using h.1⟩

/-- Rational frame lattice `Λ_x = {b ∈ B | b_f · x ∈ 𝒪_{B,f}}` for `x ∈ B(𝔸_f)ˣ`. -/
def carayolFrameLattice {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (x : carayolAdelicUnits D (cmCompositum F d)) :
    Submodule ℤ (carayolAlg D (cmCompositum F d)) where
  carrier := {b | carayolDiagEmbE D (cmCompositum F d) b * x.val ∈ adelicCarayolOrder 𝒪 d}
  zero_mem' := by simp
  add_mem' ha hb := by
    change carayolDiagEmbE D (cmCompositum F d) (_ + _) * x.val ∈ adelicCarayolOrder 𝒪 d
    rw [map_add, add_mul]; exact (adelicCarayolOrder 𝒪 d).add_mem ha hb
  smul_mem' n b hb := by
    change carayolDiagEmbE D (cmCompositum F d) (n • b) * x.val ∈ adelicCarayolOrder 𝒪 d
    rw [map_zsmul, smul_mul_assoc]
    exact (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hb n

/-- Adelic torsion quotient `B(𝔸_f) / 𝒪_{B,f}`. -/
abbrev carayolAdelicTorsion {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] : Type :=
  carayolAdelicAlg D (cmCompositum F d) ⧸ (adelicCarayolOrder 𝒪 d).toAddSubgroup

/-- The torsion class map `b ↦ [b_f · x] ∈ B(𝔸_f) / 𝒪_{B,f}`. -/
def carayolTorsionClass {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (x : carayolAdelicUnits D (cmCompositum F d)) :
    carayolAlg D (cmCompositum F d) →+ carayolAdelicTorsion 𝒪 d where
  toFun b := QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) b * x.val)
  map_zero' := by simp
  map_add' a b := by simp [map_add, add_mul, QuotientAddGroup.mk_add]

private def coordQuat {R : Type*} [CommRing R] {a b : R} (i : Fin 4) (q : ℍ[R, a, b]) : R :=
  match i with | 0 => q.re | 1 => q.imI | 2 => q.imJ | 3 => q.imK

private def carayolBasis (D : QuatAlg F) (E : Type) [Field E] [Algebra F E] (i : Fin 4) :
    carayolAlg D E :=
  match i with | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩

private def adelicTupleEquiv (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    carayolAdelicAlg D E ≃ₜ (Fin 4 → New.𝔸f E) :=
  let e := QuaternionAlgebra.equivTuple
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  { toEquiv := e, continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr (by
      show Continuous (fun v : Fin 4 → New.𝔸f E ↦ e (e.symm v))
      simp only [Equiv.apply_symm_apply]
      exact (continuous_id : Continuous (fun v : Fin 4 → New.𝔸f E ↦ v))) }

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma adelicTupleEquiv_apply {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (x : carayolAdelicAlg D E) (i : Fin 4) :
    adelicTupleEquiv D E x i = coordQuat i x := by fin_cases i <;> rfl

private def affAdelic {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E]
    (a : carayolAdelicAlg D E) (u : (New.𝔸f E)ˣ) : carayolAdelicAlg D E ≃ₜ carayolAdelicAlg D E :=
  let e := adelicTupleEquiv D E
  let h : (Fin 4 → New.𝔸f E) ≃ₜ (Fin 4 → New.𝔸f E) :=
    { toFun f i := e a i + u.val * f i, invFun f i := (u⁻¹ : (New.𝔸f E)ˣ).val * (f i - e a i)
      left_inv f := funext fun i ↦ by dsimp; simp [← mul_assoc, ← Units.val_mul]
      right_inv f := funext fun i ↦ by dsimp; simp [← mul_assoc, ← Units.val_mul]
      continuous_toFun := continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
      continuous_invFun := continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).sub continuous_const) }
  e.trans (h.trans e.symm)

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma affAdelic_apply {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E]
    (a y : carayolAdelicAlg D E) (u : (New.𝔸f E)ˣ) : affAdelic a u y = a + u.val • y := by
  apply (adelicTupleEquiv D E).injective; ext i
  have h1 : adelicTupleEquiv D E (affAdelic a u y) i =
      adelicTupleEquiv D E a i + u.val * adelicTupleEquiv D E y i := by simp [affAdelic]
  rw [h1, adelicTupleEquiv_apply, adelicTupleEquiv_apply, adelicTupleEquiv_apply]; fin_cases i <;> rfl

private def stdAdelicBox (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    Set (carayolAdelicAlg D E) := {x | ∀ i : Fin 4, coordQuat i x ∈ New.Ô E}

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma stdAdelicBox_top {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E] :
    IsOpen (stdAdelicBox D E) ∧ IsCompact (stdAdelicBox D E) := by
  rw [show stdAdelicBox D E = adelicTupleEquiv D E ⁻¹' Set.pi Set.univ (fun _ : Fin 4 ↦ (New.Ô E : Set (New.𝔸f E))) from by
    ext x; simp [stdAdelicBox, adelicTupleEquiv_apply]]
  exact ⟨(isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).preimage (adelicTupleEquiv D E).continuous,
    (adelicTupleEquiv D E).isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ New.isCompact_Ô)⟩

private lemma exists_nat_smul_stdAdelicBox_subset {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    ∃ N₁ : ℕ, 0 < N₁ ∧ (∀ i : Fin 4, (N₁ : ℤ) • carayolBasis D (cmCompositum F d) i ∈ carayolOrder 𝒪 d) ∧
      (∀ y ∈ stdAdelicBox D (cmCompositum F d), (N₁ : ℤ) • y ∈ adelicCarayolOrder 𝒪 d) := by
  let E := cmCompositum F d; let B := carayolAlg D E
  have h_one (x : B) : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x ∈ carayolOrder 𝒪 d :=
    Submodule.span_induction (p := fun z _ ↦ ∃ n : ℕ, 0 < n ∧ (n : ℤ) • z ∈ carayolOrder 𝒪 d)
      (fun y hy ↦ ⟨1, one_pos, by simpa using hy⟩) ⟨1, one_pos, by simp⟩
      (fun u v _ _ ⟨n₁, hn₁, hu⟩ ⟨n₂, hn₂, hv⟩ ↦ ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, by
        rw [show ((n₁ * n₂ : ℕ) : ℤ) • (u + v) = (n₂ : ℤ) • ((n₁ : ℤ) • u) + (n₁ : ℤ) • ((n₂ : ℤ) • v) by
          rw [smul_add, smul_smul, smul_smul]; push_cast; ring_nf]
        exact (carayolOrder 𝒪 d).add_mem ((carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hu _)
          ((carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hv _)⟩)
      (fun q u _ ⟨n₁, hn₁, hu⟩ ↦ ⟨n₁ * q.den, Nat.mul_pos hn₁ q.pos, by
        rw [show ((n₁ * q.den : ℕ) : ℤ) • (q • u) = q.num • ((n₁ : ℤ) • u) by
          simp_rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1; push_cast; rw [mul_assoc, Rat.den_mul_eq_num]; ring]
        exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hu _⟩)
      (carayolOrder_span_rat 𝒪 d ▸ Submodule.mem_top : x ∈ Submodule.span ℚ (carayolOrder 𝒪 d : Set B))
  choose n hn_pos hn_mem using fun i : Fin 4 ↦ h_one (carayolBasis D E i)
  let N₁ : ℕ := ∏ i : Fin 4, n i
  have hbasis (i : Fin 4) : (N₁ : ℤ) • carayolBasis D E i ∈ carayolOrder 𝒪 d := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    dsimp only [N₁]; rw [hk, Nat.cast_mul, mul_comm, mul_smul]; exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem (hn_mem i) _
  refine ⟨N₁, Finset.prod_pos fun i _ ↦ hn_pos i, hbasis, fun y hy w ↦ ?_⟩
  let Bw := carayolLocalAlg D E w
  have hdiag (i : Fin 4) : carayolEvalAtE D E w (carayolDiagEmbE D E (carayolBasis D E i)) =
      match i with | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩ := by
    fin_cases i <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (change (New.evalAt w) (algebraMap E (New.𝔸f E) _) = _; simp [carayolBasis])
  have hsum : carayolEvalAtE D E w y = ∑ i : Fin 4, algebraMap (New.LocField w) (carayolLocalAlg D E w) (coordQuat i y w) *
      carayolEvalAtE D E w (carayolDiagEmbE D E (carayolBasis D E i)) := by
    dsimp only [E] at *; rw [show carayolEvalAtE D (cmCompositum F d) w y = ⟨y.re w, y.imI w, y.imJ w, y.imK w⟩ from rfl, Fin.sum_univ_four]
    simp_rw [show ∀ r : New.LocField w, algebraMap (New.LocField w) (carayolLocalAlg D (cmCompositum F d) w) r = ⟨r, 0, 0, 0⟩ from fun _ ↦ rfl, hdiag, coordQuat, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_add_mk]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (dsimp only; ring)
  rw [map_zsmul, hsum, Finset.smul_sum]
  refine (localCarayolOrder 𝒪 d w).sum_mem fun i _ ↦ ?_
  rw [← mul_smul_comm, ← map_zsmul, ← map_zsmul]
  exact (localCarayolOrder 𝒪 d w).mul_mem
    (Subring.subset_closure (Or.inl ⟨⟨coordQuat i y w, New.mem_LocInt.mpr (New.mem_Ô.mp (hy i) w)⟩, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨_, hbasis i, rfl⟩))

omit [NumberField.IsTotallyReal F] in
private lemma carayolOrder_subset_finite_span {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) :
    ∃ T : Finset (carayolAlg D (cmCompositum F d)), (carayolOrder 𝒪 d : Set (carayolAlg D (cmCompositum F d))) ⊆
      (Submodule.span ℤ (T : Set (carayolAlg D (cmCompositum F d))) : Set (carayolAlg D (cmCompositum F d))) := by
  classical
  let E := cmCompositum F d; let ι := algebraMap F E
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg; obtain ⟨sE, hsE⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 E)
  let T : Finset (carayolAlg D E) := (sE ×ˢ s).image fun p ↦ (p.1 : E) • quatMap ι p.2
  let M : Submodule ℤ (carayolAlg D E) := Submodule.span ℤ (T : Set (carayolAlg D E))
  have hgen (r : 𝓞 E) {y : D.Carrier} (hy : y ∈ s) : (r : E) • quatMap ι y ∈ M :=
    Submodule.span_induction (p := fun (r₀ : 𝓞 E) _ ↦ (r₀ : E) • quatMap ι y ∈ M)
      (fun r₀ hr₀ ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r₀, y), Finset.mem_product.mpr ⟨hr₀, hy⟩, rfl⟩)))
      (by simp) (fun r₁ r₂ _ _ h₁ h₂ ↦ by push_cast; rw [add_smul]; exact M.add_mem h₁ h₂)
      (fun n r₀ _ h₀ ↦ by rw [show ((n • r₀ : 𝓞 E) : E) = n • (r₀ : E) from map_zsmul (algebraMap (𝓞 E) E) n r₀, smul_assoc]; exact M.smul_mem n h₀)
      (hsE.symm ▸ Submodule.mem_top : r ∈ Submodule.span ℤ (sE : Set (𝓞 E)))
  have hprod (r : 𝓞 E) {g : D.Carrier} (hg : g ∈ 𝒪.carrier) : (r : E) • quatMap ι g ∈ M := by
    obtain ⟨c, rfl⟩ := hs_span g hg; rw [map_sum, Finset.smul_sum]; refine M.sum_mem fun y _ ↦ ?_
    rw [show quatMap ι ((c y : F) • (y : D.Carrier)) = ι (c y : F) • quatMap ι y.1 from by
      rcases y.1 with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, Algebra.smul_def], smul_smul]
    exact hgen (r * algebraMap (𝓞 F) (𝓞 E) (c y)) y.2
  have hmul_mem : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := fun x hx ↦
    Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ M, x * y ∈ M) (fun t₁ ht₁ y hy ↦
      Submodule.span_induction (p := fun y _ ↦ t₁ * y ∈ M) (fun t₂ ht₂ ↦ by
        obtain ⟨⟨r₁, y₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
        obtain ⟨⟨r₂, y₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
        dsimp only; rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← (quatMap ι).map_mul, ← (algebraMap (𝓞 E) E).map_mul]
        exact hprod (r₁ * r₂) (𝒪.carrier.mul_mem (hs_mem y₁ (Finset.mem_product.mp hp₁).2)
          (hs_mem y₂ (Finset.mem_product.mp hp₂).2)))
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact M.add_mem h₁ h₂)
        (fun n _ _ h₀ ↦ by rw [mul_smul_comm]; exact M.smul_mem n h₀) hy)
      (fun _ _ ↦ by simp) (fun _ _ _ _ h₁ h₂ y hy ↦ by rw [add_mul]; exact M.add_mem (h₁ y hy) (h₂ y hy))
      (fun n _ _ h₀ y hy ↦ by rw [smul_mul_assoc]; exact M.smul_mem n (h₀ y hy)) hx
  refine ⟨T, fun x hx ↦ ?_⟩; change x ∈ M
  induction hx using Subring.closure_induction with
  | mem y hy => rcases hy with ⟨r, rfl⟩ | ⟨g, hg, rfl⟩
                · dsimp only; rw [show (⟨(r : E), 0, 0, 0⟩ : carayolAlg D E) = (r : E) • quatMap ι 1 from by
                    rw [map_one, ← Algebra.algebraMap_eq_smul_one]; rfl]; exact hprod r 𝒪.carrier.one_mem
                · simpa using hprod 1 hg
  | zero => exact M.zero_mem | one => simpa using hprod 1 𝒪.carrier.one_mem
  | add _ _ _ _ ha hb => exact M.add_mem ha hb | neg _ _ ha => exact M.neg_mem ha
  | mul _ _ _ _ ha hb => exact hmul_mem _ ha _ hb

omit [NumberField.IsTotallyReal F] in
private lemma exists_nat_smul_adelicCarayolOrder_subset {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] : ∃ N₂ : ℕ, 0 < N₂ ∧ ∀ x ∈ adelicCarayolOrder 𝒪 d, (N₂ : ℤ) • x ∈ stdAdelicBox D (cmCompositum F d) := by
  let E := cmCompositum F d; obtain ⟨T, hT⟩ := carayolOrder_subset_finite_span (F := F) 𝒪 d
  obtain ⟨N₂, hN₂_ne, hN₂_mem⟩ := New.exists_forall_mul_mem_Ô (fun p : T × Fin 4 ↦ algebraMap E (New.𝔸f E) (coordQuat p.2 p.1.1))
  refine ⟨N₂, Nat.pos_of_ne_zero hN₂_ne, fun x hx i ↦ New.mem_Ô.mpr fun w ↦ ?_⟩
  let Bw := carayolLocalAlg D E w; let φ := (carayolEvalAtE D E w).comp (carayolDiagEmbE D E)
  let _ : Module (New.LocInt w) Bw := Module.compHom Bw (algebraMap (New.LocInt w) (New.LocField w))
  let M₀ : Submodule (New.LocInt w) Bw := Submodule.span (New.LocInt w) (φ '' (carayolOrder 𝒪 d : Set _))
  have hM₀_mul : ∀ u ∈ M₀, ∀ v ∈ M₀, u * v ∈ M₀ := fun u hu ↦
    Submodule.span_induction (p := fun u _ ↦ ∀ v ∈ M₀, u * v ∈ M₀) (fun u₁ hu₁ v hv ↦
      Submodule.span_induction (p := fun v _ ↦ u₁ * v ∈ M₀) (fun v₁ hv₁ ↦ by
        obtain ⟨a, ha, rfl⟩ := hu₁; obtain ⟨b, hb, rfl⟩ := hv₁; rw [← map_mul]
        exact Submodule.subset_span ⟨a * b, (carayolOrder 𝒪 d).mul_mem ha hb, rfl⟩)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact M₀.add_mem h₁ h₂)
        (fun r _ _ h₀ ↦ by change u₁ * ((r : New.LocField w) • _) ∈ M₀; rw [mul_smul_comm]; exact M₀.smul_mem r h₀) hv)
      (fun _ _ ↦ by simp) (fun _ _ _ _ h₁ h₂ v hv ↦ by rw [add_mul]; exact M₀.add_mem (h₁ v hv) (h₂ v hv))
      (fun r _ _ h₀ v hv ↦ by change ((r : New.LocField w) • _) * v ∈ M₀; rw [smul_mul_assoc]; exact M₀.smul_mem r (h₀ v hv)) hu
  let R₀ : Subring Bw :=
    { carrier := M₀, zero_mem' := M₀.zero_mem, add_mem' := M₀.add_mem, neg_mem' := M₀.neg_mem
      one_mem' := Submodule.subset_span ⟨1, (carayolOrder 𝒪 d).one_mem, map_one φ⟩
      mul_mem' := fun ha hb ↦ hM₀_mul _ ha _ hb }
  have hle₁ : localCarayolOrder 𝒪 d w ≤ R₀ := Subring.closure_le.mpr <| by
    rintro u (⟨r, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [Function.comp_apply, show algebraMap (New.LocField w) Bw (algebraMap (New.LocInt w) (New.LocField w) r) =
          r • (1 : Bw) from by change algebraMap (New.LocField w) Bw (r : New.LocField w) = (r : New.LocField w) • 1; rw [Algebra.smul_def, mul_one]]
      exact M₀.smul_mem r (Submodule.subset_span ⟨1, (carayolOrder 𝒪 d).one_mem, map_one φ⟩)
    · exact Submodule.subset_span ⟨b, hb, rfl⟩
  let M₁ : Submodule (New.LocInt w) Bw := Submodule.span (New.LocInt w) (φ '' (T : Set _))
  have hle₂ : M₀ ≤ M₁ := Submodule.span_le.mpr <| by
    rintro _ ⟨b, hb, rfl⟩; exact Submodule.span_induction (p := fun z _ ↦ φ z ∈ M₁) (fun t ht ↦ Submodule.subset_span ⟨t, Finset.mem_coe.mp ht, rfl⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact M₁.add_mem ha hb)
      (fun n _ _ ha ↦ by rw [map_zsmul, ← Int.cast_smul_eq_zsmul (New.LocInt w)]; exact M₁.smul_mem _ ha) (hT hb)
  have hzM₁ : carayolEvalAtE D E w x ∈ M₁ := hle₂ (hle₁ (hx w))
  rw [show M₁ = Submodule.span (New.LocInt w) (Set.range fun t : T ↦ φ t.1) from by dsimp only [M₁]; congr 1; exact Set.image_eq_range φ (T : Set _),
    Submodule.mem_span_range_iff_exists_fun] at hzM₁
  obtain ⟨a, ha⟩ := hzM₁
  have hx_coord : coordQuat i (carayolEvalAtE D E w x) = ∑ t : T, (a t : New.LocField w) * coordQuat i (φ t.1) := by
    let proj : Bw →+ New.LocField w := { toFun := coordQuat i, map_zero' := by fin_cases i <;> rfl, map_add' := fun _ _ ↦ by fin_cases i <;> rfl }
    change proj (carayolEvalAtE D E w x) = _; rw [← ha, map_sum]; refine Finset.sum_congr rfl fun t _ ↦ by fin_cases i <;> rfl
  have heq : coordQuat i ((N₂ : ℤ) • x) w = ∑ t : T, (a t : New.LocField w) *
      ((N₂ : New.𝔸f E) * algebraMap E (New.𝔸f E) (coordQuat i t.1)) w := by
    rw [show coordQuat i ((N₂ : ℤ) • x) = (N₂ : New.𝔸f E) * coordQuat i x by fin_cases i <;> simp [coordQuat, zsmul_eq_mul]]
    change (N₂ : New.LocField w) * coordQuat i x w = _
    rw [show coordQuat i x w = coordQuat i (carayolEvalAtE D E w x) by fin_cases i <;> rfl, hx_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show coordQuat i (φ t.1) = algebraMap E (New.𝔸f E) (coordQuat i t.1) w by fin_cases i <;> rfl]
    show (N₂ : New.LocField w) * ((a t : New.LocField w) * (algebraMap E (New.𝔸f E) (coordQuat i t.1)) w) =
      (a t : New.LocField w) * ((N₂ : New.LocField w) * (algebraMap E (New.𝔸f E) (coordQuat i t.1)) w); ring
  exact New.mem_LocInt.mp (heq.symm ▸ (New.LocInt w).sum_mem fun t _ ↦
    (New.LocInt w).toSubring.mul_mem (a t).2 (New.mem_LocInt.mpr (New.mem_Ô.mp (hN₂_mem (t, i)) w)))

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma affAdelic_zero_natCast {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (hn : n ≠ 0) (y : carayolAdelicAlg D E) :
    affAdelic (0 : carayolAdelicAlg D E) (New.isUnit_natCast_finAdele (E := E) hn).unit y = (n : ℤ) • y := by
  rw [affAdelic_apply, zero_add]; apply (adelicTupleEquiv D E).injective; ext i
  rw [adelicTupleEquiv_apply, adelicTupleEquiv_apply]; fin_cases i <;> simp [coordQuat, zsmul_eq_mul]

theorem isOpen_adelicCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    IsOpen (adelicCarayolOrder 𝒪 d : Set (carayolAdelicAlg D (cmCompositum F d))) := by
  let E := cmCompositum F d; obtain ⟨N₁, hN₁_pos, _, hN₁⟩ := exists_nat_smul_stdAdelicBox_subset 𝒪 d
  let Φ := affAdelic (0 : carayolAdelicAlg D E) (New.isUnit_natCast_finAdele (E := E) hN₁_pos.ne').unit
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ⟨affAdelic x 1 '' (Φ '' stdAdelicBox D E),
    fun _ ⟨u, ⟨y, hy, hy_eq⟩, hu_eq⟩ ↦ by
      rw [← hu_eq, ← hy_eq, affAdelic_apply, Units.val_one, one_smul, affAdelic_zero_natCast hN₁_pos.ne']
      exact (adelicCarayolOrder 𝒪 d).add_mem hx (hN₁ y hy),
    (affAdelic x 1).isOpen_image.mpr (Φ.isOpen_image.mpr (stdAdelicBox_top (D := D)).1),
    ⟨0, ⟨0, fun i ↦ by fin_cases i <;> simp [coordQuat], by rw [affAdelic_zero_natCast hN₁_pos.ne', smul_zero]⟩,
      by rw [affAdelic_apply, Units.val_one, one_smul, add_zero]⟩⟩

theorem isCompact_adelicCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    IsCompact (adelicCarayolOrder 𝒪 d : Set (carayolAdelicAlg D (cmCompositum F d))) := by
  let E := cmCompositum F d; let S : Set (carayolAdelicAlg D E) := adelicCarayolOrder 𝒪 d
  have hS_open : IsOpen S := isOpen_adelicCarayolOrder 𝒪 d
  have hS_open_compl : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun x hx ↦
    ⟨affAdelic x 1 '' S, fun _ ⟨y, hy, hy_eq⟩ hmem ↦ hx <| by
      rw [← hy_eq, affAdelic_apply, Units.val_one, one_smul] at hmem
      rw [show x = (x + y) - y by abel]; exact (adelicCarayolOrder 𝒪 d).sub_mem hmem hy,
      (affAdelic x 1).isOpen_image.mpr hS_open,
      ⟨0, (adelicCarayolOrder 𝒪 d).zero_mem, by rw [affAdelic_apply, Units.val_one, one_smul, add_zero]⟩⟩
  obtain ⟨N₂, hN₂_pos, hN₂⟩ := exists_nat_smul_adelicCarayolOrder_subset 𝒪 d
  let Φ := affAdelic (0 : carayolAdelicAlg D E) (New.isUnit_natCast_finAdele (E := E) hN₂_pos.ne').unit
  exact ((stdAdelicBox_top (D := D)).2.image Φ.symm.continuous).of_isClosed_subset
    (isOpen_compl_iff.mp hS_open_compl) fun x hx ↦
      ⟨Φ x, by rw [affAdelic_zero_natCast hN₂_pos.ne']; exact hN₂ x hx, Φ.symm_apply_apply x⟩

theorem carayolFrameLattice_left_stable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (x : carayolAdelicUnits D (cmCompositum F d)) {a b : carayolAlg D (cmCompositum F d)}
    (ha : a ∈ carayolOrder 𝒪 d) (hb : b ∈ carayolFrameLattice 𝒪 d x) :
    a * b ∈ carayolFrameLattice 𝒪 d x := by
  let _ := ‹NumberField.IsTotallyReal F›
  have ha_adel : carayolDiagEmbE D (cmCompositum F d) a ∈ adelicCarayolOrder 𝒪 d := fun w ↦
    Subring.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  change carayolDiagEmbE D (cmCompositum F d) (a * b) * x.val ∈ adelicCarayolOrder 𝒪 d
  rw [map_mul, mul_assoc]; exact (adelicCarayolOrder 𝒪 d).mul_mem ha_adel hb

theorem carayolFrameLattice_right_inv {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (x : carayolAdelicUnits D (cmCompositum F d)) {u : carayolAdelicUnits D (cmCompositum F d)}
    (hu : u ∈ adelicCarayolOrderUnits 𝒪 d) :
    carayolFrameLattice 𝒪 d (x * u) = carayolFrameLattice 𝒪 d x := by
  let _ := ‹NumberField.IsTotallyReal F›; ext b
  change (carayolDiagEmbE D (cmCompositum F d) b * (x * u).val ∈ adelicCarayolOrder 𝒪 d) ↔
    (carayolDiagEmbE D (cmCompositum F d) b * x.val ∈ adelicCarayolOrder 𝒪 d)
  rw [Units.val_mul, ← mul_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ (adelicCarayolOrder 𝒪 d).mul_mem h hu.1⟩
  simpa [mul_assoc, ← Units.val_mul] using (adelicCarayolOrder 𝒪 d).mul_mem h hu.2

theorem carayolFrameLattice_commensurable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] (x : carayolAdelicUnits D (cmCompositum F d)) :
    ∃ M₁ M₂ : ℕ, 0 < M₁ ∧ 0 < M₂ ∧
      (∀ b ∈ carayolOrder 𝒪 d, (M₁ : ℤ) • b ∈ carayolFrameLattice 𝒪 d x) ∧
      (∀ b ∈ carayolFrameLattice 𝒪 d x, (M₂ : ℤ) • b ∈ carayolOrder 𝒪 d) := by
  let E := cmCompositum F d
  obtain ⟨N₁, hN₁_pos, hbasis, hN₁⟩ := exists_nat_smul_stdAdelicBox_subset 𝒪 d
  obtain ⟨N₂, hN₂_pos, hN₂⟩ := exists_nat_smul_adelicCarayolOrder_subset 𝒪 d
  obtain ⟨k₁, hk₁_ne, hk₁⟩ := New.exists_forall_mul_mem_Ô (fun i : Fin 4 ↦ coordQuat i x.val)
  obtain ⟨k₂, hk₂_ne, hk₂⟩ := New.exists_forall_mul_mem_Ô (fun i : Fin 4 ↦ coordQuat i (x⁻¹ : carayolAdelicUnits D E).val)
  have hbox (k : ℕ) (y : carayolAdelicAlg D E) (hk : ∀ i, (k : New.𝔸f E) * coordQuat i y ∈ New.Ô E) :
      (k : ℤ) • y ∈ stdAdelicBox D E := fun i ↦ by
    rw [show coordQuat i ((k : ℤ) • y) = (k : New.𝔸f E) * coordQuat i y by fin_cases i <;> simp [coordQuat, zsmul_eq_mul]]; exact hk i
  refine ⟨N₁ * k₁, (N₁ * N₂) * (N₁ * k₂), Nat.mul_pos hN₁_pos (Nat.pos_of_ne_zero hk₁_ne),
    Nat.mul_pos (Nat.mul_pos hN₁_pos hN₂_pos) (Nat.mul_pos hN₁_pos (Nat.pos_of_ne_zero hk₂_ne)), ?_, ?_⟩
  · intro b hb
    have h_one : ((N₁ * k₁ : ℕ) : ℤ) • (1 : carayolAlg D E) ∈ carayolFrameLattice 𝒪 d x := by
      change carayolDiagEmbE D E (((N₁ * k₁ : ℕ) : ℤ) • 1) * x.val ∈ adelicCarayolOrder 𝒪 d
      rw [map_zsmul, map_one, smul_mul_assoc, one_mul, Nat.cast_mul, mul_smul]; exact hN₁ _ (hbox k₁ x.val hk₁)
    rw [show ((N₁ * k₁ : ℕ) : ℤ) • b = b * (((N₁ * k₁ : ℕ) : ℤ) • (1 : carayolAlg D E)) by rw [mul_smul_comm, mul_one]]
    exact carayolFrameLattice_left_stable 𝒪 d x hb h_one
  · intro b hb; let p : carayolAlg D E := ((N₁ * k₂ : ℕ) : ℤ) • b
    have hxinv : ((N₁ * k₂ : ℕ) : ℤ) • (x⁻¹ : carayolAdelicUnits D E).val ∈ adelicCarayolOrder 𝒪 d := by
      rw [Nat.cast_mul, mul_smul]; exact hN₁ _ (hbox k₂ _ hk₂)
    have hp_adel : carayolDiagEmbE D E p ∈ adelicCarayolOrder 𝒪 d := by
      have hprod := (adelicCarayolOrder 𝒪 d).mul_mem hb hxinv
      rwa [show (carayolDiagEmbE D E b * x.val) * (((N₁ * k₂ : ℕ) : ℤ) • (x⁻¹ : carayolAdelicUnits D E).val) =
        carayolDiagEmbE D E p by rw [mul_smul_comm, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← map_zsmul]] at hprod
    have hcoord_int (i : Fin 4) : IsIntegral ℤ (coordQuat i ((N₂ : ℤ) • p)) := New.algebraMap_mem_Ô.mp <| by
      have hi := hN₂ _ hp_adel i; rw [← map_zsmul] at hi
      rwa [← show coordQuat i (carayolDiagEmbE D E ((N₂ : ℤ) • p)) =
        algebraMap E (New.𝔸f E) (coordQuat i ((N₂ : ℤ) • p)) by fin_cases i <;> rfl]
    have hsum : ((N₂ : ℤ) • p) = ∑ i : Fin 4, coordQuat i ((N₂ : ℤ) • p) • carayolBasis D E i := by
      rcases (N₂ : ℤ) • p with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Fin.sum_univ_four, coordQuat, carayolBasis, smul_eq_mul]
    have hp_mem : ((N₁ * N₂ : ℕ) : ℤ) • p ∈ carayolOrder 𝒪 d := by
      have hN₁₂ : ((N₁ * N₂ : ℕ) : ℤ) • p = ∑ i : Fin 4,
          (⟨(⟨coordQuat i ((N₂ : ℤ) • p), hcoord_int i⟩ : 𝓞 E), 0, 0, 0⟩ : carayolAlg D E) * ((N₁ : ℤ) • carayolBasis D E i) := by
        rw [Nat.cast_mul, mul_smul]; conv_lhs => rw [hsum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_comm]; rcases carayolBasis D E i with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul]
      rw [hN₁₂]; exact (carayolOrder 𝒪 d).sum_mem fun i _ ↦
        (carayolOrder 𝒪 d).mul_mem (Subring.subset_closure (Or.inl ⟨⟨coordQuat i ((N₂ : ℤ) • p), hcoord_int i⟩, rfl⟩)) (hbasis i)
    rwa [Nat.cast_mul, mul_smul]

theorem carayolTorsionClass_surjective {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (x : carayolAdelicUnits D (cmCompositum F d)) :
    Function.Surjective (carayolTorsionClass 𝒪 d x) := by
  let E := cmCompositum F d; intro q; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  let z : carayolAdelicAlg D E := y * (x⁻¹ : carayolAdelicUnits D E).val
  let f : carayolAdelicAlg D E → carayolAdelicAlg D E := fun u ↦ (u - z) * x.val; let e := adelicTupleEquiv D E
  have hsub_cont : Continuous (fun u : carayolAdelicAlg D E ↦ u - z) := by
    rw [show (fun u : carayolAdelicAlg D E ↦ u - z) = fun u ↦ e.symm (e u - e z) from
      funext fun u ↦ e.injective (by rw [e.apply_symm_apply]; ext i; fin_cases i <;> rfl)]
    exact e.symm.continuous.comp ((continuous_id.sub continuous_const).comp e.continuous)
  let U : Set (carayolAdelicAlg D E) := f ⁻¹' (adelicCarayolOrder 𝒪 d : Set _)
  have hzU : z ∈ U := by change f z ∈ adelicCarayolOrder 𝒪 d; simp [f, (adelicCarayolOrder 𝒪 d).zero_mem]
  obtain ⟨I, Ui, hUi_mem, hUi_sub⟩ := isOpen_pi_iff.mp (e.isOpen_image.mpr ((isOpen_adelicCarayolOrder 𝒪 d).preimage
    ((continuous_carayolAdelicAlg_mul D E).comp (hsub_cont.prodMk continuous_const)))) _ ⟨z, hzU, rfl⟩
  have hc (i : Fin 4) : ∃ a : E, i ∈ I → algebraMap E (New.𝔸f E) a ∈ Ui i := by
    by_cases hi : i ∈ I
    · obtain ⟨a, ha⟩ := New.denseRange_algebraMap_finAdele.exists_mem_open (hUi_mem i hi).1 ⟨_, (hUi_mem i hi).2⟩; exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose c hc using hc; let b : carayolAlg D E := ⟨c 0, c 1, c 2, c 3⟩
  obtain ⟨u, huU, hu_eq⟩ := hUi_sub (a := e (carayolDiagEmbE D E b)) fun i hi ↦ by
    fin_cases i <;> simpa [e, adelicTupleEquiv_apply, coordQuat, carayolDiagEmbE, quatMap, b] using hc _ hi
  have hdiff : carayolDiagEmbE D E b * x.val - y ∈ (adelicCarayolOrder 𝒪 d).toAddSubgroup := by
    rw [← show f (carayolDiagEmbE D E b) = carayolDiagEmbE D E b * x.val - y by simp [f, z, sub_mul, mul_assoc, ← Units.val_mul]]
    rw [e.injective hu_eq] at huU; exact huU
  exact ⟨b, QuotientAddGroup.eq.mpr (by convert (adelicCarayolOrder 𝒪 d).toAddSubgroup.neg_mem hdiff using 1; abel)⟩

theorem carayolTorsionClass_ker {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (x : carayolAdelicUnits D (cmCompositum F d)) (b : carayolAlg D (cmCompositum F d)) :
    carayolTorsionClass 𝒪 d x b = 0 ↔ b ∈ carayolFrameLattice 𝒪 d x := by
  let _ := ‹NumberField.IsTotallyReal F›
  change QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) b * x.val) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff (carayolDiagEmbE D (cmCompositum F d) b * x.val)
end Lib.HilbertGalois.Carayol
