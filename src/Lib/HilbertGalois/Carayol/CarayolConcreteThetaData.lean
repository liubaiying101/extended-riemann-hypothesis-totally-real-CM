module

public import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.HilbertGalois.Carayol.CarayolThetaClosure
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.FieldTheory.Galois.Complex

/-!
# `G'`-indexed Carayol theta-null complex point data

From `(F, D, τ₀, hindef, 𝒪, d, e₀, P, Q, b, N₀, r)` (`r ≥ 3` odd, `N₁ = r² N₀`, fixed odd
dual torsion `J = carayolBaseDualQuot ... N₁`, fixed level torsion `I`), constructs canonical
theta coordinates on every `(f, z) : CarayolSignedFrame d e₀ × UpperHalfPlane` and populates
`CarayolComplexPointData F d R`.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule
open scoped NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Fixed level-torsion lattice `{y ∈ B | r^i · y ∈ Λ₀^∨(N₁)}`. -/
def carayolLevelLat {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r i : ℕ) : Submodule ℤ (carayolAlg D (cmCompositum F d)) where
  carrier := {y | (r ^ i : ℤ) • y ∈ carayolBaseDualLat 𝒪 d α Q b N₁}
  zero_mem' := by simp
  add_mem' ha hb := by
    change (r ^ i : ℤ) • (_ + _) ∈ carayolBaseDualLat 𝒪 d α Q b N₁
    rw [smul_add]; exact add_mem ha hb
  smul_mem' n y hy := by
    change (r ^ i : ℤ) • (n • y) ∈ carayolBaseDualLat 𝒪 d α Q b N₁
    rw [smul_comm]; exact smul_mem _ n hy

/-- Fixed level-torsion index type `I_lev = carayolLevelLat / (Λ₀ ∩ carayolLevelLat)`. -/
abbrev carayolLevelQuot {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r i : ℕ) : Type :=
  carayolLevelLat 𝒪 d α Q b N₁ r i ⧸
    (carayolSelfDualFrameLat 𝒪 d α Q b 1).comap (carayolLevelLat 𝒪 d α Q b N₁ r i).subtype

/-- Uniform theta-space rank function `σ(j) = √(#T(r^j · N₁))`. -/
def carayolConcreteRanks {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r : ℕ) (j : ℕ) : ℕ :=
  (Nat.card (carayolBaseDualQuot 𝒪 d α Q b (r ^ j * N₁))).sqrt

omit [NumberField.IsTotallyReal F] in
private lemma carayolOrder_finite_free {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    let O_sub : Submodule ℤ (carayolAlg D (cmCompositum F d)) := (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
    Module.Finite ℤ O_sub ∧ Module.Free ℤ O_sub := by
  classical
  let E := cmCompositum F d; let B := carayolAlg D E; let O_sub : Submodule ℤ B := (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg; let bE := RingOfIntegers.basis E
  let T : Finset B := (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 E))).biUnion
    fun i ↦ s.image fun y ↦ ((bE i : E) • quatMap (algebraMap F E) y)
  let M : Submodule ℤ B := Submodule.span ℤ (T : Set B)
  have h_mem_M (r : 𝓞 E) (g : D.Carrier) (hg : g ∈ 𝒪.carrier) : (r : E) • quatMap (algebraMap F E) g ∈ M := by
    obtain ⟨c, rfl⟩ := hs_span g hg; rw [map_sum, Finset.smul_sum]; refine Submodule.sum_mem _ fun y _ ↦ ?_
    have hsmul : quatMap (algebraMap F E) ((c y : F) • (y : D.Carrier)) = algebraMap F E (c y : F) • quatMap (algebraMap F E) y.1 := by
      rcases y.1 with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, Algebra.smul_def]
    let a : 𝓞 E := r * algebraMap (𝓞 F) (𝓞 E) (c y)
    rw [hsmul, smul_smul, show (r : E) * algebraMap F E (c y : F) = (a : E) from rfl, ← bE.sum_repr a]; push_cast; rw [Finset.sum_smul]
    exact Submodule.sum_mem _ fun i _ ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩)))
  have h_mul_M : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := fun x hx y hy ↦ by
    revert y hy
    refine Submodule.span_induction (fun x hxT y hy ↦ Submodule.span_induction (fun y hyT ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact M.add_mem ha hb) (fun n _ _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem n ha) hy)
      (fun _ _ ↦ by simp) (fun _ _ _ _ ha hb y hy ↦ by rw [add_mul]; exact M.add_mem (ha y hy) (hb y hy))
      (fun n _ _ ha y hy ↦ by rw [smul_mul_assoc]; exact M.smul_mem n (ha y hy)) hx
    obtain ⟨i₁, -, h₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hxT); obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, -, h₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hyT); obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h₂
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul (quatMap (algebraMap F E))]; exact h_mem_M (bE i₁ * bE i₂) (g₁ * g₂) (𝒪.carrier.mul_mem (hs_mem g₁ hg₁) (hs_mem g₂ hg₂))
  have h_le : O_sub ≤ M := fun x hx ↦ by
    change x ∈ carayolOrder 𝒪 d at hx
    induction hx using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨r, rfl⟩ | ⟨g, hg, rfl⟩
      · dsimp only
        rw [show ({ re := (r : E), imI := 0, imJ := 0, imK := 0 } : B) = (r : E) • quatMap (algebraMap F E) 1 from by rw [map_one, Algebra.smul_def, mul_one]; rfl]
        exact h_mem_M r 1 𝒪.carrier.one_mem
      · simpa using h_mem_M 1 g hg
    | zero => exact M.zero_mem
    | one => simpa using h_mem_M 1 1 𝒪.carrier.one_mem
    | add _ _ _ _ ha hb => exact M.add_mem ha hb
    | neg _ _ ha => exact M.neg_mem ha
    | mul _ _ _ _ ha hb => exact h_mul_M _ ha _ hb
  have _ : Module.Finite ℤ O_sub := Module.Finite.of_injective (Submodule.inclusion h_le) (Submodule.inclusion_injective h_le)
  have _ : HasUniqueDiv B := .of_module_rat _; have _ : Module.IsTorsionFree ℤ O_sub := Function.Injective.moduleIsTorsionFree O_sub.subtype (Submodule.subtype_injective _) fun _ _ ↦ rfl
  exact ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩

private lemma selfDualFrameLat_finite_free {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) :
    let Λ₁ := carayolSelfDualFrameLat 𝒪 d α Q b 1
    Module.Finite ℤ Λ₁ ∧ Module.Free ℤ Λ₁ ∧ Module.finrank ℤ Λ₁ = 8 * Module.finrank ℚ F := by
  classical
  let E := cmCompositum F d; let B := carayolAlg D E; let O_sub : Submodule ℤ B := (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
  let Λ₁ := carayolSelfDualFrameLat 𝒪 d α Q b 1; obtain ⟨hO_fin, hO_free⟩ := carayolOrder_finite_free 𝒪 d
  obtain ⟨-, M₁, M₂, hM₁, hM₂, h1, h2⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1; have _ : HasUniqueDiv B := .of_module_rat _
  let φ₁ : O_sub →ₗ[ℤ] Λ₁ := ⟨⟨fun x ↦ ⟨(M₁ : ℤ) • x.1, h1 x.1 x.2⟩, fun _ _ ↦ Subtype.ext (smul_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (smul_comm _ _ _)⟩
  let φ₂ : Λ₁ →ₗ[ℤ] O_sub := ⟨⟨fun x ↦ ⟨(M₂ : ℤ) • x.1, h2 x.1 x.2⟩, fun _ _ ↦ Subtype.ext (smul_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (smul_comm _ _ _)⟩
  have hφ₁_inj : Function.Injective φ₁ := fun x y h ↦ Subtype.ext <| smul_right_injective B (r := (M₁ : ℚ)) (Nat.cast_ne_zero.mpr hM₁.ne') <| by
    have h' : (M₁ : ℤ) • x.1 = (M₁ : ℤ) • y.1 := congrArg Subtype.val h; simpa only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast] using h'
  have hφ₂_inj : Function.Injective φ₂ := fun x y h ↦ Subtype.ext <| smul_right_injective B (r := (M₂ : ℚ)) (Nat.cast_ne_zero.mpr hM₂.ne') <| by
    have h' : (M₂ : ℤ) • x.1 = (M₂ : ℤ) • y.1 := congrArg Subtype.val h; simpa only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast] using h'
  have _ : Module.Finite ℤ Λ₁ := Module.Finite.of_injective φ₂ hφ₂_inj; have _ : Module.IsTorsionFree ℤ Λ₁ := Function.Injective.moduleIsTorsionFree Λ₁.subtype (Submodule.subtype_injective _) fun _ _ ↦ rfl
  let bO := Module.Free.chooseBasis ℤ O_sub; let v : Module.Free.ChooseBasisIndex ℤ O_sub → B := fun i ↦ (bO i : B)
  have hv_linQ : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).mp (bO.linearIndependent.map' O_sub.subtype (Submodule.ker_subtype _))
  have hv_spanQ : Submodule.span ℚ (Set.range v) = ⊤ := by
    have h_im : Set.range v = O_sub.subtype '' Set.range bO := by ext x; simp [v]
    rw [← Submodule.span_span_of_tower ℤ, h_im, ← Submodule.map_span, bO.span_eq, Submodule.map_top, Submodule.range_subtype]; exact carayolOrder_span_rat 𝒪 d
  let bQ := Module.Basis.mk hv_linQ hv_spanQ.ge; have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  refine ⟨inferInstance, Module.free_of_finite_type_torsion_free', (le_antisymm (LinearMap.finrank_le_finrank_of_injective hφ₂_inj)
    (LinearMap.finrank_le_finrank_of_injective hφ₁_inj)).trans ?_⟩
  rw [Module.finrank_eq_card_basis bO, ← Module.finrank_eq_card_basis bQ]; exact carayolAlg_finrank_rat D E (cmCompositum_finrank_eq_two F hd)

private lemma finite_and_card_quot_nsmul {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M] {m : ℕ} (hm : 0 < m) :
    let S : AddSubgroup M := (LinearMap.range ((m : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))).toAddSubgroup
    Finite (M ⧸ S) ∧ Nat.card (M ⧸ S) = m ^ Module.finrank ℤ M := by
  intro S; have _ : NeZero m := ⟨hm.ne'⟩; let k := Module.finrank ℤ M; let b := Module.finBasis ℤ M
  let q : M →+ (Fin k → ZMod m) := ⟨⟨fun x i ↦ (b.repr x i : ZMod m), by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
  have hq_surj : Function.Surjective q := fun f ↦ ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (f i).val), by ext i; simp [q]⟩
  have hq_ker : q.ker = S := by
    ext x; rw [AddMonoidHom.mem_ker, funext_iff]; simp only [Pi.zero_apply]
    change (∀ i, (b.repr x i : ZMod m) = 0) ↔ x ∈ S
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, S, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ i ↦ ⟨b.repr y i, by rw [← hy]; simp⟩⟩
    choose c hc using hx; refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), b.repr.injective (by ext i; simp [hc i])⟩
  rw [← hq_ker]; let e := QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj
  refine ⟨Finite.of_equiv _ e.toEquiv.symm, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_eq_fintype_card, ZMod.card]

private lemma finite_and_card_of_surj {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ψ : G →+ H) (hsurj : Function.Surjective ψ) (hfinK : Finite ψ.ker) (hfinH : Finite H) :
    Finite G ∧ Nat.card G = Nat.card ψ.ker * Nat.card H := by
  let _ := hfinK; let _ := hfinH; let eQ := QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj
  let eProd : G ≃ ψ.ker × H :=
    { toFun := fun g ↦ (⟨g - (QuotientAddGroup.mk g : G ⧸ ψ.ker).out, (QuotientAddGroup.eq_zero_iff _).mp (by simp)⟩, eQ (QuotientAddGroup.mk g))
      invFun := fun ⟨k, h⟩ ↦ k.1 + (eQ.symm h).out, left_inv := fun g ↦ by simp
      right_inv := fun ⟨k, h⟩ ↦ by
        have hk : (QuotientAddGroup.mk (k.1 + (eQ.symm h).out) : G ⧸ ψ.ker) = eQ.symm h := by
          rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr k.2, zero_add, QuotientAddGroup.out_eq']
        exact Prod.ext (Subtype.ext (by simp [hk])) (by simp [hk]) }
  exact ⟨Finite.of_equiv _ eProd.symm, by rw [Nat.card_congr eProd, Nat.card_prod]⟩

private lemma nsmul_quot_props {V : Type*} [AddCommGroup V] [Module ℚ V] (L D : Submodule ℤ V)
    [Module.Finite ℤ L] [Module.Free ℤ L] {m : ℕ} (hm : 0 < m)
    (hfinD : Finite (D ⧸ (L.comap D.subtype).toAddSubgroup)) :
    let M : Submodule ℤ V :=
      { carrier := {y | (m : ℤ) • y ∈ D}, zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change (m : ℤ) • (_ + _) ∈ D; rw [smul_add]; exact D.add_mem ha hb
        smul_mem' := fun n y hy ↦ by change (m : ℤ) • (n • y) ∈ D; rw [smul_comm]; exact D.smul_mem n hy }
    Finite (M ⧸ (L.comap M.subtype).toAddSubgroup) ∧ ∃ k : ℕ, k ∣ m ^ Module.finrank ℤ L ∧
      Nat.card (M ⧸ (L.comap M.subtype).toAddSubgroup) = k * Nat.card (D ⧸ (L.comap D.subtype).toAddSubgroup) ∧
      (L ≤ D → k = m ^ Module.finrank ℤ L) := by
  intro M; have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinv (z : V) : (m : ℤ) • ((m : ℚ)⁻¹ • z) = z := by rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hm_ne, one_smul]
  let ψ : (M ⧸ (L.comap M.subtype).toAddSubgroup) →+ (D ⧸ (L.comap D.subtype).toAddSubgroup) :=
    QuotientAddGroup.lift (L.comap M.subtype).toAddSubgroup
      ⟨⟨fun y ↦ QuotientAddGroup.mk ⟨(m : ℤ) • y.1, y.2⟩, by simp⟩, fun x y ↦ by
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _; rw [← QuotientAddGroup.mk_add]; congr 1; ext; simp [smul_add]⟩
      fun y hy ↦ by rw [AddMonoidHom.mem_ker]; change QuotientAddGroup.mk _ = 0; rw [QuotientAddGroup.eq_zero_iff]; exact L.smul_mem (m : ℤ) hy
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨⟨d, hd⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk ⟨(m : ℚ)⁻¹ • d, by change (m : ℤ) • ((m : ℚ)⁻¹ • d) ∈ D; rwa [hinv]⟩, congrArg QuotientAddGroup.mk (Subtype.ext (hinv d))⟩
  let Q := L ⧸ (LinearMap.range ((m : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))).toAddSubgroup
  let toL : ψ.ker →+ Q :=
    { toFun := fun ⟨q, hq⟩ ↦ QuotientAddGroup.mk ⟨(m : ℤ) • q.out.1, by have h1 : ψ q = 0 := hq; rw [← QuotientAddGroup.out_eq' q] at h1; exact (QuotientAddGroup.eq_zero_iff _).mp h1⟩
      map_zero' := by change QuotientAddGroup.mk _ = 0; rw [QuotientAddGroup.eq_zero_iff]; exact ⟨⟨_, (QuotientAddGroup.eq_zero_iff _).mp (QuotientAddGroup.out_eq' (0 : M ⧸ (L.comap M.subtype).toAddSubgroup))⟩, rfl⟩
      map_add' := fun ⟨q₁, _⟩ ⟨q₂, _⟩ ↦ by
        rw [← QuotientAddGroup.mk_add]; refine QuotientAddGroup.eq.mpr ⟨⟨_, (QuotientAddGroup.eq_zero_iff _).mp
          (show (QuotientAddGroup.mk (q₁.out + q₂.out - (q₁ + q₂).out) : M ⧸ (L.comap M.subtype).toAddSubgroup) = 0 by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_self])⟩,
          Subtype.ext <| by change (m : ℤ) • (q₁.out.1 + q₂.out.1 - (q₁ + q₂).out.1) = -((m : ℤ) • (q₁ + q₂).out.1) + ((m : ℤ) • q₁.out.1 + (m : ℤ) • q₂.out.1); simp only [smul_sub, smul_add]; abel⟩ }
  have htoL_inj : Function.Injective toL := fun ⟨q₁, _⟩ ⟨q₂, _⟩ h ↦ Subtype.ext <| by
    obtain ⟨⟨x, _⟩, hx_eq⟩ := QuotientAddGroup.eq.mp h
    have hx' : (m : ℤ) • x = -((m : ℤ) • q₁.out.1) + (m : ℤ) • q₂.out.1 := congrArg Subtype.val hx_eq
    have hsub : q₂.out.1 - q₁.out.1 = x := smul_right_injective V (r := (m : ℚ)) hm_ne <| by
      dsimp only; rw [smul_sub, ← Int.cast_natCast m, Int.cast_smul_eq_zsmul ℚ, Int.cast_smul_eq_zsmul ℚ, Int.cast_smul_eq_zsmul ℚ, hx']; abel
    change q₁ = q₂; rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂]
    exact QuotientAddGroup.eq.mpr (by change -q₁.out.1 + q₂.out.1 ∈ L; rwa [neg_add_eq_sub, hsub])
  have htoL_surj (hLD : L ≤ D) : Function.Surjective toL := fun y ↦ by
    obtain ⟨⟨l, hl⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hm_mem : (m : ℚ)⁻¹ • l ∈ M := by change (m : ℤ) • ((m : ℚ)⁻¹ • l) ∈ D; rw [hinv]; exact hLD hl
    let q : M ⧸ (L.comap M.subtype).toAddSubgroup := QuotientAddGroup.mk ⟨(m : ℚ)⁻¹ • l, hm_mem⟩
    have hq_ker : q ∈ ψ.ker := by change QuotientAddGroup.mk _ = (0 : D ⧸ (L.comap D.subtype).toAddSubgroup); rw [QuotientAddGroup.eq_zero_iff]; change (m : ℤ) • _ ∈ L; rwa [hinv]
    have hdiff : (q.out.1 : V) - (m : ℚ)⁻¹ • l ∈ L := (QuotientAddGroup.eq_zero_iff _).mp
      (show (QuotientAddGroup.mk (q.out - ⟨(m : ℚ)⁻¹ • l, hm_mem⟩) : M ⧸ (L.comap M.subtype).toAddSubgroup) = 0 by rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self])
    refine ⟨⟨q, hq_ker⟩, QuotientAddGroup.eq.mpr ⟨⟨_, L.neg_mem hdiff⟩, Subtype.ext ?_⟩⟩
    change (m : ℤ) • (-(q.out.1 - (m : ℚ)⁻¹ • l)) = -((m : ℤ) • q.out.1) + l; rw [smul_neg, smul_sub, hinv]; abel
  obtain ⟨hfinK, hcardK⟩ := finite_and_card_quot_nsmul (M := L) hm
  obtain ⟨hfinM, hcardM⟩ := finite_and_card_of_surj ψ hsurj (Finite.of_injective toL htoL_inj) hfinD
  let S : AddSubgroup Q := toL.range; have _ := hfinK
  let eQ : Q ≃ S × (Q ⧸ S) :=
    { toFun := fun q ↦ (⟨q - (QuotientAddGroup.mk q : Q ⧸ S).out, (QuotientAddGroup.eq_zero_iff _).mp (by simp)⟩, QuotientAddGroup.mk q)
      invFun := fun ⟨s, p⟩ ↦ s.1 + p.out, left_inv := fun q ↦ by simp
      right_inv := fun ⟨s, p⟩ ↦ by
        have hp : (QuotientAddGroup.mk (s.1 + p.out) : Q ⧸ S) = p := by
          rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr s.2, zero_add, QuotientAddGroup.out_eq']
        exact Prod.ext (Subtype.ext (by simp [hp])) (by simp [hp]) }
  let eS : ψ.ker ≃ S := Equiv.ofBijective (fun x ↦ ⟨toL x, x, rfl⟩) ⟨fun _ _ h ↦ htoL_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  exact ⟨hfinM, Nat.card ψ.ker, ⟨Nat.card (Q ⧸ S), by rw [← hcardK, Nat.card_congr eQ, Nat.card_prod, Nat.card_congr eS]⟩, hcardM,
    fun hLD ↦ by rw [Nat.card_congr (Equiv.ofBijective toL ⟨htoL_inj, htoL_surj hLD⟩), hcardK]⟩

theorem finite_and_odd_dualQuot_r2 {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ} {N₀ r : ℕ}
    (hN₀_pos : 0 < N₀) (hr_odd : Odd r) (hr_pos : 0 < r) (hQ_r : ∀ q ∈ Q, ¬ q ∣ r)
    (hN₀_le : carayolSelfDualFrameLat 𝒪 d α Q b 1 ≤ carayolBaseDualLat 𝒪 d α Q b N₀)
    (hfin₀ : Finite (carayolBaseDualQuot 𝒪 d α Q b N₀))
    (hodd₀ : Odd (Nat.card (carayolBaseDualQuot 𝒪 d α Q b N₀)))
    (hQ₀ : ∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d α Q b N₀)) :
    Finite (carayolBaseDualQuot 𝒪 d α Q b (r ^ 2 * N₀)) ∧
      Odd (Nat.card (carayolBaseDualQuot 𝒪 d α Q b (r ^ 2 * N₀))) ∧
      ∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d α Q b (r ^ 2 * N₀)) := by
  let _ := hN₀_pos; let _ := hN₀_le; let Λ₁ := carayolSelfDualFrameLat 𝒪 d α Q b 1; let D₀ := carayolBaseDualLat 𝒪 d α Q b N₀
  obtain ⟨hΛ_fin, hΛ_free, -⟩ := selfDualFrameLat_finite_free 𝒪 d α Q b
  have hD₁_eq : carayolBaseDualLat 𝒪 d α Q b (r ^ 2 * N₀) =
      { carrier := {y | ((r ^ 2 : ℕ) : ℤ) • y ∈ D₀}, zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change ((r ^ 2 : ℕ) : ℤ) • (_ + _) ∈ D₀; rw [smul_add]; exact D₀.add_mem ha hb
        smul_mem' := fun n y hy ↦ by change ((r ^ 2 : ℕ) : ℤ) • (n • y) ∈ D₀; rw [smul_comm]; exact D₀.smul_mem n hy } := by
    ext y; refine forall₂_congr fun a ha ↦ exists_congr fun m ↦ ?_
    have hstar : carayolStar (((r ^ 2 : ℕ) : ℤ) • y) = ((r ^ 2 : ℕ) : ℤ) • carayolStar y := by rcases y with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStar]
    have hsmul : carayolForm α (carayolTwistSkew F D d α) a (((r ^ 2 : ℕ) : ℤ) • y) = ((r ^ 2 : ℕ) : ℚ) * carayolForm α (carayolTwistSkew F D d α) a y := by
      change Algebra.trace ℚ _ (quatTrd (a * carayolTwistSkew F D d α * ((α⁻¹ : _).val * carayolStar (((r ^ 2 : ℕ) : ℤ) • y) * α.val))) = _
      rw [hstar, mul_smul_comm, smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul, zsmul_eq_mul]; push_cast; rfl
    rw [hsmul]; push_cast; ring_nf
  obtain ⟨hfinM, k, hk_dvd, hcardM, -⟩ := nsmul_quot_props Λ₁ D₀ (by positivity : 0 < r ^ 2) hfin₀
  have hfin₁ : Finite (carayolBaseDualQuot 𝒪 d α Q b (r ^ 2 * N₀)) := by dsimp only [carayolBaseDualQuot]; rw [hD₁_eq]; exact hfinM
  have hcard₁ : Nat.card (carayolBaseDualQuot 𝒪 d α Q b (r ^ 2 * N₀)) = k * Nat.card (carayolBaseDualQuot 𝒪 d α Q b N₀) := by dsimp only [carayolBaseDualQuot]; rw [hD₁_eq]; exact hcardM
  have hodd_k : Odd k := by obtain ⟨c, hc⟩ := hk_dvd; exact (Nat.odd_mul.mp (hc ▸ (hr_odd.pow (n := 2)).pow)).1
  refine ⟨hfin₁, hcard₁ ▸ Nat.odd_mul.mpr ⟨hodd_k, hodd₀⟩, fun q hq hdvd ↦ ?_⟩
  rw [hcard₁] at hdvd; rcases (hQ q hq).dvd_mul.mp hdvd with hq_k | hq_0
  · exact hQ_r q hq ((hQ q hq).dvd_of_dvd_pow ((hQ q hq).dvd_of_dvd_pow (hq_k.trans hk_dvd)))
  · exact hQ₀ q hq hq_0

theorem finite_carayolLevelQuot {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    {Q : Finset ℕ} {b : ℕ → ℤ} {N₁ r : ℕ} (hr_pos : 0 < r) (i : ℕ)
    (hfin : Finite (carayolBaseDualQuot 𝒪 d α Q b N₁)) :
    Finite (carayolLevelQuot 𝒪 d α Q b N₁ r i) := by
  let Λ₁ := carayolSelfDualFrameLat 𝒪 d α Q b 1; let D₁ := carayolBaseDualLat 𝒪 d α Q b N₁
  obtain ⟨hΛ_fin, hΛ_free, -⟩ := selfDualFrameLat_finite_free 𝒪 d α Q b
  exact (nsmul_quot_props Λ₁ D₁ (pow_pos hr_pos i) hfin).1

private lemma equiv_of_card_eq {α β : Type*} [Finite α] [Finite β] (h : Nat.card α = Nat.card β) : Nonempty (β ≃ α) :=
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β; ⟨Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h.symm)⟩

private lemma card_nsmul_mem_of_finite {V : Type*} [AddCommGroup V] (L D : Submodule ℤ V) [Finite (D ⧸ (L.submoduleOf D).toAddSubgroup)]
    {x : V} (hx : x ∈ D) : Nat.card (D ⧸ (L.submoduleOf D).toAddSubgroup) • x ∈ L := by
  let q : D ⧸ (L.submoduleOf D).toAddSubgroup := QuotientAddGroup.mk ⟨x, hx⟩; obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard q
  have h0 : Nat.card (D ⧸ (L.submoduleOf D).toAddSubgroup) • q = 0 := by rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0

/-- **Concrete `P1` Producer**: constructs cut degree `i_cut`, concrete `CarayolComplexPointData`
with `κ ≃ CarayolSignedFrame d e₀ × UpperHalfPlane`, and full theta-torus data on every `(f, z)`. -/
theorem exists_carayol_concrete_pointData {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d),
      (∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) →
      carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) P.α.val) ∈
        localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D (cmCompositum F d) w
        (carayolDiagEmbE D (cmCompositum F d) (P.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {N₀ r : ℕ} (hN₀_pos : 0 < N₀) (hr3 : 3 ≤ r) (hr_odd : Odd r) (hQ_r : ∀ q ∈ Q, ¬ q ∣ r)
    (hN₀ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u (N₀ • v) = 1)
    (hN₀_le : carayolSelfDualFrameLat 𝒪 d P.α Q b 1 ≤ carayolBaseDualLat 𝒪 d P.α Q b N₀)
    (hfin₀ : Finite (carayolBaseDualQuot 𝒪 d P.α Q b N₀))
    (hodd₀ : Odd (Nat.card (carayolBaseDualQuot 𝒪 d P.α Q b N₀)))
    (hQ₀ : ∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d P.α Q b N₀))
    (R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)) :
    ∃ (i_cut : ℕ) (C : CarayolComplexPointData F d R)
      (eJ : C.J ≃ carayolBaseDualQuot 𝒪 d P.α Q b (r ^ 2 * N₀))
      (eκ : C.κ ≃ CarayolSignedFrame d e₀ × UpperHalfPlane),
      New.Variety.ThetaNull.IsCutDegree C.J i_cut r
        (carayolConcreteRanks 𝒪 d P.α Q b (r ^ 2 * N₀) r) ∧
      (∀ c : R, C.emb c = cmEmbAt F d τ₀ (c : cmCompositum F d)) ∧
      ∀ n : C.κ,
        let f := (eκ n).1; let z := (eκ n).2
        let L := carayolBetaPeriodLattice 𝒪 d P.α Q b f z
        ∃ (B : New.ThetaTori.LatticeForm L)
          (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
          (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
          (hodd : Odd (Nat.card (CarayolDualTorsion B)))
          (eT : CarayolDualTorsion B ≃+ carayolBaseDualQuot 𝒪 d P.α Q b (r ^ 2 * N₀))
          (Λ : AddSubgroup (CarayolDualTorsion B))
          (θ₀ : carayolTangentSpace F → ℂ)
          (pt : C.I → carayolTangentSpace F),
          (∀ u v, B u v = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) (r ^ 2 * N₀) z u v) ∧
          (∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) ∧
          (∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
            ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1) ∧
          carayolRTorsionLattice L r ≤ lagrangianLattice B Λ ∧
          θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction hact hodd).multiplier ∧
          θ₀ ≠ 0 ∧
          (∀ j ≤ i_cut, ∀ x : carayolTangentSpace F, r ^ j • x ∈ B.dualLattice →
            ∃ a : C.I, pt a - x ∈ L) ∧
          (∀ j : ℕ, Module.finrank ℂ ((r ^ j • B).thetaSpace
              ((carayolRescaledAction hact hodd).multiplier ^ r ^ j)) =
            carayolConcreteRanks 𝒪 d P.α Q b (r ^ 2 * N₀) r j) ∧
          (∀ (v : carayolTangentSpace F) (t : C.J),
            C.fiberCoords n v t = carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm (eJ t)) v) ∧
          (∀ (a : C.I) (t : C.J), C.levelCoords n a t = C.fiberCoords n (pt a) t) := by
  classical
  have hr_pos : 0 < r := by omega
  let N₁ := r ^ 2 * N₀; have hN₁_pos : 0 < N₁ := by positivity
  obtain ⟨hfin₁, hodd₁, -⟩ := finite_and_odd_dualQuot_r2 𝒪 d hQ hN₀_pos hr_odd hr_pos hQ_r hN₀_le hfin₀ hodd₀ hQ₀
  let J := carayolBaseDualQuot 𝒪 d P.α Q b N₁; let σ := carayolConcreteRanks 𝒪 d P.α Q b N₁ r
  obtain ⟨i_cut, hi_cut⟩ := (New.Variety.ThetaNull.eventually_isCutDegree J r σ).exists
  let I := carayolLevelQuot 𝒪 d P.α Q b N₁ r i_cut; have hfinI : Finite I := finite_carayolLevelQuot 𝒪 d hr_pos i_cut hfin₁
  let κ := CarayolSignedFrame d e₀ × UpperHalfPlane; let Λ₁ := carayolSelfDualFrameLat 𝒪 d P.α Q b 1
  have hΛ₁_le_D₁ : Λ₁ ≤ carayolBaseDualLat 𝒪 d P.α Q b N₁ := hN₀_le.trans fun y hy a ha ↦ let ⟨m, hm⟩ := hy a ha; ⟨(r ^ 2 : ℤ) * m, by simp [N₁]; rw [mul_assoc, hm]⟩
  obtain ⟨hΛ_fin, hΛ_free, hΛ_rk⟩ := selfDualFrameLat_finite_free 𝒪 d P.α Q b; have hri_pos : 0 < r ^ i_cut := pow_pos hr_pos i_cut
  obtain ⟨-, kI, -, hcard_I, hkI_eq⟩ := nsmul_quot_props Λ₁ (carayolBaseDualLat 𝒪 d P.α Q b N₁) hri_pos hfin₁
  have hcard_I_eq : Nat.card I = (r ^ i_cut) ^ (8 * Module.finrank ℚ F) * Nat.card J := by rw [hkI_eq hΛ₁_le_D₁, hΛ_rk] at hcard_I; exact hcard_I
  have h_finrank_tan : Module.finrank ℝ (carayolTangentSpace F) = 8 * Module.finrank ℚ F := by
    have hcard_inf : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
    rw [← Module.finrank_mul_finrank ℝ ℂ (carayolTangentSpace F), Complex.finrank_real_complex]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, Fintype.card_fin, hcard_inf]; ring
  have h_pair_pow (k : ℕ) : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u ((k * N₀) • v) = 1 := fun u hu v hv ↦ by
    rw [show (k * N₀) • v = N₀ • (k • v) from by simp only [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_mul, mul_comm (k : ℤ), mul_smul]]; exact hN₀ u hu (k • v) (nsmul_mem hv k)
  have h_fib_data : ∀ n : κ, let f := n.1; let z := n.2; let L := carayolBetaPeriodLattice 𝒪 d P.α Q b f z
      ∃ (B : New.ThetaTori.LatticeForm L) (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
        (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d)) (hodd : Odd (Nat.card (CarayolDualTorsion B)))
        (eT : CarayolDualTorsion B ≃+ J) (Λ : AddSubgroup (CarayolDualTorsion B)) (θ₀ : carayolTangentSpace F → ℂ) (pt : I → carayolTangentSpace F),
        (∀ u v, B u v = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z u v) ∧ (∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) ∧
        (∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1) ∧
        carayolRTorsionLattice L r ≤ lagrangianLattice B Λ ∧ θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction hact hodd).multiplier ∧
        θ₀ ≠ 0 ∧ (∀ j ≤ i_cut, ∀ x : carayolTangentSpace F, r ^ j • x ∈ B.dualLattice → ∃ a : I, pt a - x ∈ L) ∧
        (∀ j : ℕ, Module.finrank ℂ ((r ^ j • B).thetaSpace ((carayolRescaledAction hact hodd).multiplier ^ r ^ j)) = σ j) ∧
        (∀ v : carayolTangentSpace F, ∃ t : CarayolDualTorsion B, carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ t v ≠ 0) := by
    rintro ⟨f, z⟩; let L := carayolBetaPeriodLattice 𝒪 d P.α Q b f z
    have _ : New.IsFullRankLattice L := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b f z
    obtain ⟨B₀, Fcm₀, hB₀, hFcm₀, ⟨hact₀⟩, -⟩ := exists_carayolBeta_hermitianAction_and_dualEquiv hindef 𝒪 d P h0 hram hα_unit hN₀_pos hN₀ f z
    obtain ⟨B, Fcm, hB, hFcm, ⟨hact⟩, ⟨eT⟩⟩ := exists_carayolBeta_hermitianAction_and_dualEquiv hindef 𝒪 d P h0 hram hα_unit hN₁_pos (h_pair_pow (r ^ 2)) f z
    have hB_eq : B = (r ^ 2) • B₀ := by ext u v; simp only [hB, smul_apply, hB₀, carayolHermitianPair, N₁, Nat.cast_mul, nsmul_eq_mul]; push_cast; ring
    have hFcm_eq : Fcm = Fcm₀ := RingHom.ext fun c ↦ ContinuousLinearMap.ext fun u ↦ by rw [hFcm, hFcm₀]
    subst hB_eq; subst hFcm_eq; let T := CarayolDualTorsion ((r ^ 2) • B₀); have hfin_T : Finite T := Finite.of_equiv _ eT.toEquiv.symm
    have hodd : Odd (Nat.card T) := by rwa [Nat.card_congr eT.toEquiv]
    obtain ⟨Λ, hΛ_tor, hΛ_lag⟩ := exists_lagrangian_containing_torsion hact₀ r (by omega)
    have hLr_le : carayolRTorsionLattice L r ≤ lagrangianLattice ((r ^ 2) • B₀) Λ := fun x hx ↦ by
      have hx_dual : x ∈ ((r ^ 2) • B₀).dualLattice := fun l hl ↦ by
        obtain ⟨k, hk⟩ := hact₀.riemannForm_integral (r • x) hx l hl; refine ⟨r * k, ?_⟩
        have ha : B₀.riemannForm (r • x) l = (r : ℝ) * B₀.riemannForm x l := by simp only [← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hb : ((r ^ 2) • B₀).riemannForm x l = (r : ℝ) ^ 2 * B₀.riemannForm x l := by rw [map_nsmul]; simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow]
        rw [hb, show (r * k : ℤ) = (r : ℝ) * k from by push_cast; rfl, ← hk, ha]; ring
      refine ⟨⟨x, hx_dual⟩, hΛ_tor _ (by change r • (QuotientAddGroup.mk ⟨x, hx_dual⟩ : T) = 0; rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact hx), rfl⟩
    let h₁ := carayolRescaledAction hact hodd
    have hβ_stab : ∀ l ∈ lagrangianLattice ((r ^ 2) • B₀) Λ,
        Fcm (carayolRescaledBeta ((r ^ 2) • B₀) (carayolHalfInt F d)) l ∈ lagrangianLattice ((r ^ 2) • B₀) Λ := fun l hl ↦ by
      obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual hact hΛ_lag
      rw [show Fcm (carayolRescaledBeta ((r ^ 2) • B₀) (carayolHalfInt F d)) l = Fcm (carayolHalfInt F d) (Nat.card T • l) - (Nat.card T / 2) • l by
        rw [carayolRescaledBeta, map_sub, map_nsmul, map_natCast, sub_apply, smul_apply, ← map_nsmul (Fcm (carayolHalfInt F d))]; congr 1]
      exact Submodule.sub_mem _ (h_le (hact.map_mem _ _ (let _ := hfin_T; card_nsmul_mem_of_finite L ((r ^ 2) • B₀).dualLattice fun m hm ↦ (h_self.ge hl) m (h_le hm)))) (nsmul_mem hl _)
    obtain ⟨-, θ₀, hθ₀_mem, hθ₀_ne⟩ := exists_unique_lagrangianTheta h₁ hΛ_lag hβ_stab
    let h₀_res : New.ThetaTori.IsHermitianAction L B₀ Fcm (carayolRescaledBeta ((r ^ 2) • B₀) (carayolHalfInt F d)) :=
      { map_mem := hact₀.map_mem, conj_symm := hact₀.conj_symm, pos := hact₀.pos, adjoint := hact₀.adjoint, riemannForm_integral := hact₀.riemannForm_integral, star_eq_one_sub := h₁.star_eq_one_sub }
    have h_nonvan : ∀ v : carayolTangentSpace F, ∃ t : T, carayolThetaCoord h₁ θ₀ t v ≠ 0 := carayolThetaCoord_basepoint_free h₀_res (by omega) hΛ_lag hθ₀_mem hθ₀_ne
    have hL_rk : Module.finrank ℤ L = 8 * Module.finrank ℚ F := by rw [ZLattice.rank ℝ L, h_finrank_tan]
    obtain ⟨hfin_MV, kV, -, hcard_MV, hkV_eq⟩ := nsmul_quot_props L ((r ^ 2) • B₀).dualLattice hri_pos hfin_T
    have hcard_T_eq : Nat.card (↥((r ^ 2) • B₀).dualLattice ⧸ (L.comap ((r ^ 2) • B₀).dualLattice.subtype).toAddSubgroup) = Nat.card J := Nat.card_congr eT.toEquiv
    rw [hkV_eq hact.isAppellHumbert.le_dualLattice, hL_rk, hcard_T_eq, ← hcard_I_eq] at hcard_MV
    have _ := hfin_MV; obtain ⟨eI⟩ := equiv_of_card_eq hcard_MV
    refine ⟨(r ^ 2) • B₀, Fcm, hact, hodd, eT, Λ, θ₀, fun a ↦ (eI a).out.1, hB, hFcm, hΛ_lag, hLr_le, hθ₀_mem, hθ₀_ne, fun j hj x hx ↦ ?_, fun j ↦ ?_, h_nonvan⟩
    · have hx_i : ((r ^ i_cut : ℕ) : ℤ) • x ∈ ((r ^ 2) • B₀).dualLattice := by
        rw [show ((r ^ i_cut : ℕ) : ℤ) • x = ((r ^ (i_cut - j) : ℕ) : ℤ) • (r ^ j • x) by
          rw [← Nat.cast_smul_eq_nsmul ℤ (r ^ j), ← mul_smul, ← Nat.cast_mul, ← pow_add, show i_cut - j + j = i_cut by omega]]
        exact (((r ^ 2) • B₀).dualLattice).smul_mem ((r ^ (i_cut - j) : ℕ) : ℤ) hx
      let a := eI.symm (QuotientAddGroup.mk ⟨x, hx_i⟩); have hmem := QuotientAddGroup.eq.mp ((QuotientAddGroup.out_eq' (eI a)).trans (eI.apply_symm_apply (QuotientAddGroup.mk ⟨x, hx_i⟩)))
      exact ⟨a, by rw [show (eI a).out.1 - x = -(-(eI a).out.1 + x) by abel]; exact L.neg_mem (by simpa only [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_neg, Submodule.coe_add] using hmem)⟩
    · let Nj := r ^ j * N₁; have hNj_pos : 0 < Nj := by positivity
      obtain ⟨Bj, -, hBj, -, -, ⟨eTj⟩⟩ := exists_carayolBeta_hermitianAction_and_dualEquiv hindef 𝒪 d P h0 hram hα_unit hNj_pos
        (fun u hu v hv ↦ by rw [show Nj = r ^ j * r ^ 2 * N₀ from (mul_assoc _ _ _).symm]; exact h_pair_pow (r ^ j * r ^ 2) u hu v hv) f z
      have hBj_eq : Bj = r ^ j • ((r ^ 2) • B₀) := by ext u v; rw [hBj]; simp only [smul_apply, hB₀, carayolHermitianPair, Nj, N₁, Nat.cast_mul, nsmul_eq_mul]; push_cast; ring
      let hj_act := h₁.nsmul (m := r ^ j) (pow_ne_zero j hr_pos.ne')
      have hj_mult : hj_act.multiplier = h₁.multiplier ^ r ^ j := by
        ext x; dsimp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier, Pi.pow_apply]; rw [← Complex.exp_natCast_mul]; congr 1
        have hrj (y) : (r ^ j • ((r ^ 2) • B₀)).riemannForm y x = (r ^ j : ℝ) * ((r ^ 2) • B₀).riemannForm y x := by rw [map_nsmul]; simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow]
        rw [hrj]; push_cast; ring
      have _ := hj_act.isAppellHumbert; have _ := New.isPosRiemann_of_re_pos hj_act.pos; have hsq := hj_act.isAppellHumbert.finrank_thetaSpace_sq
      rw [hj_mult, show L.toAddSubgroup.relIndex (r ^ j • ((r ^ 2) • B₀)).dualLattice.toAddSubgroup = Nat.card (CarayolDualTorsion Bj) from by rw [← hBj_eq]; rfl, Nat.card_congr eTj.toEquiv] at hsq; dsimp only [σ, carayolConcreteRanks]; rw [← hsq, Nat.sqrt_eq']
  choose B Fcm hact hodd eT Λ θ₀ pt hB_eq hFcm_eq hΛ_eq hLr_le hθ₀_mem hθ₀_ne hpt hrank h_nonvan using h_fib_data
  let : Fintype J := Fintype.ofFinite J; let : Fintype I := Fintype.ofFinite I
  let C : CarayolComplexPointData F d R := { J := J, I := I, κ := κ, emb := CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.subtype), fiberCoords := fun n v t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) v, fiberCoords_ne := fun n v ↦ let ⟨t, ht⟩ := h_nonvan n v; Function.ne_iff.mpr ⟨eT n t, by simpa using ht⟩, levelCoords := fun n a t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a), levelCoords_ne := fun n a ↦ let ⟨t, ht⟩ := h_nonvan n (pt n a); Function.ne_iff.mpr ⟨eT n t, by simpa using ht⟩ }
  exact ⟨i_cut, C, Equiv.refl J, Equiv.refl κ, hi_cut, fun _ ↦ rfl, fun n ↦ ⟨B n, Fcm n, hact n, hodd n, eT n, Λ n, θ₀ n, pt n, hB_eq n, hFcm_eq n, hΛ_eq n, hLr_le n, hθ₀_mem n, hθ₀_ne n, hpt n, hrank n, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
end Lib.HilbertGalois.Carayol
