module

public import Lib.HilbertModularForms.Silliman.Theta.AdelicSplitJoin
public import Lib.HilbertModularForms.Silliman.Theta.AdelicTestFn
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.AdelicUnimodularLattice
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Group.OpenSubgroup.CosetDecomposition

/-!
# Splitting `𝔸ᶠ^{m+m} ≅ 𝔸ᶠ^m × 𝔸ᶠ^m`, `H^m`-Transport, and `SL₂` Block Matrices

Dimension-generic (`n = m + m`) adelic vector splitting and block matrices:
* `dotVec`, `splitVec`, `Fin.append` algebra and `Q_mulVec_U_append` / `B_mulVec_U_append`;
* `L_adelic_indicator_mem_TestFn`, `TestFn_mul_addChar_quad`, `toU` / `fromU` transport;
* `appendHomeomorph` and `measurePreserving_append`;
* `sl2BlockMat m M` realizing `(u₁, u₂) ↦ [u₁, u₂] * M` on `Fin (m + m) → 𝔸ᶠ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NNReal

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (splitA splitB TestFn mem_TestFn_iff
  mulVecHomeomorph TestFn_precomp_GL isLocallyConstant_finiteAdeleAddChar muVec
  muVec_integralAdeles_pi)

section SplitJoin

variable {m : ℕ} {α : Type*}

/-- Standard dot product on `Fin m → A`. -/
def dotVec {A : Type*} [CommRing A] (u v : Fin m → A) : A :=
  ∑ j : Fin m, u j * v j

/-- Split `Fin (m + m) → α` into its first `m` and last `m` coordinates. -/
def splitVec (x : Fin (m + m) → α) : (Fin m → α) × (Fin m → α) :=
  (fun j ↦ x (Fin.castAdd m j), fun j ↦ x (Fin.natAdd m j))

@[simp]
theorem splitVec_append (u₁ u₂ : Fin m → α) : splitVec (Fin.append u₁ u₂) = (u₁, u₂) := by
  ext j
  · exact Fin.append_left u₁ u₂ j
  · exact Fin.append_right u₁ u₂ j

@[simp]
theorem append_splitVec (x : Fin (m + m) → α) : Fin.append (splitVec x).1 (splitVec x).2 = x :=
  funext <| Fin.addCases (fun j ↦ Fin.append_left _ _ j) (fun j ↦ Fin.append_right _ _ j)

@[simp]
theorem append_add [AddCommMonoid α] (u₁ u₂ v₁ v₂ : Fin m → α) :
    Fin.append u₁ u₂ + Fin.append v₁ v₂ = Fin.append (u₁ + v₁) (u₂ + v₂) :=
  funext <| Fin.addCases
    (fun j ↦ by simp only [Pi.add_apply, Fin.append_left])
    (fun j ↦ by simp only [Pi.add_apply, Fin.append_right])

@[simp]
theorem append_neg [AddCommGroup α] (u₁ u₂ : Fin m → α) :
    -Fin.append u₁ u₂ = Fin.append (-u₁) (-u₂) :=
  funext <| Fin.addCases
    (fun j ↦ by simp only [Pi.neg_apply, Fin.append_left])
    (fun j ↦ by simp only [Pi.neg_apply, Fin.append_right])

@[simp]
theorem append_smul {R : Type*} [SMul R α] (c : R) (u₁ u₂ : Fin m → α) :
    c • Fin.append u₁ u₂ = Fin.append (c • u₁) (c • u₂) :=
  funext <| Fin.addCases
    (fun j ↦ by simp only [Pi.smul_apply, Fin.append_left])
    (fun j ↦ by simp only [Pi.smul_apply, Fin.append_right])

end SplitJoin

section DotAndForms

variable {F : Type} [Field F] [NumberField F] {m p : ℕ}

theorem dotVec_add_left (u₁ u₂ v : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    dotVec (u₁ + u₂) v = dotVec u₁ v + dotVec u₂ v := by
  simp [dotVec, add_mul, Finset.sum_add_distrib]

theorem dotVec_add_right (u v₁ v₂ : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    dotVec u (v₁ + v₂) = dotVec u v₁ + dotVec u v₂ := by
  simp [dotVec, mul_add, Finset.sum_add_distrib]

theorem dotVec_smul_left (c : 𝔸ᶠ[𝓞 F, F]) (u v : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    dotVec (c • u) v = c * dotVec u v := by
  simp [dotVec, Finset.mul_sum, mul_assoc]

theorem dotVec_smul_right (c : 𝔸ᶠ[𝓞 F, F]) (u v : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    dotVec u (c • v) = c * dotVec u v := by
  simp [dotVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem dotVec_comm (u v : Fin m → 𝔸ᶠ[𝓞 F, F]) : dotVec u v = dotVec v u := by
  simp [dotVec, mul_comm]

theorem dotVec_neg_left (u v : Fin m → 𝔸ᶠ[𝓞 F, F]) : dotVec (-u) v = -dotVec u v := by
  simp [dotVec, Finset.sum_neg_distrib]

theorem dotVec_neg_right (u v : Fin m → 𝔸ᶠ[𝓞 F, F]) : dotVec u (-v) = -dotVec u v := by
  simp [dotVec, Finset.sum_neg_distrib]

theorem Q_mulVec_U_append (D : ThetaLatticeData m p F) (u₁ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    Q_mat D.G (D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂)) = dotVec u₁ u₂ := by
  rw [D.U_adelic_GL_A_quad]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_left, Fin.append_right]

theorem B_mulVec_U_append (D : ThetaLatticeData m p F) (u₁ u₂ v₁ v₂ : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    B_mat D.G (D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂))
        (D.U_adelic_GL_A.val.mulVec (Fin.append v₁ v₂)) =
      dotVec u₁ v₂ + dotVec u₂ v₁ := by
  have hQ := Q_mat_add D.G D.hG_symm D.hG_even
    (D.U_adelic_GL_A.val.mulVec (Fin.append u₁ u₂))
    (D.U_adelic_GL_A.val.mulVec (Fin.append v₁ v₂))
  rw [← Matrix.mulVec_add, append_add, Q_mulVec_U_append, Q_mulVec_U_append,
    Q_mulVec_U_append] at hQ
  have hdot : dotVec (u₁ + v₁) (u₂ + v₂) =
      dotVec u₁ u₂ + dotVec v₁ v₂ + (dotVec u₁ v₂ + dotVec u₂ v₁) := by
    rw [dotVec_add_left, dotVec_add_right, dotVec_add_right, dotVec_comm v₁ u₂]; ring
  rw [hdot] at hQ
  exact add_left_cancel hQ.symm

end DotAndForms

section Transport

variable {F : Type} [Field F] [NumberField F] {m p : ℕ}

theorem L_adelic_indicator_mem_TestFn (D : ThetaLatticeData m p F)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator
        (1 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) ∈ TestFn F (m + m) := by
  let S₀ : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) := Set.univ.pi <|
    Fin.addCases (fun _ ↦ (finiteAdelicIdeal (splitA t) : Set 𝔸ᶠ[𝓞 F, F]))
      (fun _ ↦ (finiteAdelicIdeal (splitA t * splitB t) : Set 𝔸ᶠ[𝓞 F, F]))
  have hS₀_open : IsOpen S₀ := isOpen_set_pi Set.finite_univ fun i _ ↦
    Fin.addCases (fun _ ↦ by rw [Fin.addCases_left]; exact isOpen_finiteAdelicIdeal _)
      (fun _ ↦ by rw [Fin.addCases_right]; exact isOpen_finiteAdelicIdeal _) i
  have hS₀_cpt : IsCompact S₀ := isCompact_univ_pi fun i ↦
    Fin.addCases (fun _ ↦ by rw [Fin.addCases_left]; exact Units.isCompact_finiteAdelicIdeal _)
      (fun _ ↦ by rw [Fin.addCases_right]; exact Units.isCompact_finiteAdelicIdeal _) i
  have hsymm : ∀ x, (mulVecHomeomorph D.U_adelic_GL_A).symm x = D.U_adelic_GL_A⁻¹.val.mulVec x :=
    fun _ ↦ rfl
  have hL_pre : (L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])) =
      (mulVecHomeomorph D.U_adelic_GL_A).symm ⁻¹' S₀ := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, hsymm, S₀, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    change (∀ j : Fin m, _) ∧ (∀ j : Fin m, _) ↔ ∀ i : Fin (m + m), _
    exact ⟨fun h ↦ Fin.addCases (fun j ↦ by rw [Fin.addCases_left]; exact h.1 j)
        (fun j ↦ by rw [Fin.addCases_right]; exact h.2 j),
      fun h ↦ ⟨fun j ↦ by simpa only [Fin.addCases_left, SetLike.mem_coe] using h (Fin.castAdd m j),
        fun j ↦ by simpa only [Fin.addCases_right, SetLike.mem_coe] using h (Fin.natAdd m j)⟩⟩
  have hL_open : IsOpen (L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])) :=
    hL_pre ▸ hS₀_open.preimage (mulVecHomeomorph _).symm.continuous
  have hL_cpt : IsCompact (L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])) :=
    hL_pre ▸ (mulVecHomeomorph _).symm.toHomeomorph.isCompact_preimage.mpr hS₀_cpt
  rw [mem_TestFn_iff]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hL_cpt Set.support_indicator_subset⟩
  have hloc := OpenAddSubgroup.isLocallyConstant_indicator_sub
    (M := ℂ) ⟨(L_adelic D t).toAddSubgroup, hL_open⟩ 0
  convert hloc using 1
  exact funext fun x ↦ by rw [sub_zero]; rfl

theorem TestFn_mul_addChar_quad (D : ThetaLatticeData m p F) (β : F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    (fun x ↦ (finiteAdeleAddChar F (algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_mat D.G x) : ℂ) * Φ x) ∈
      TestFn F (m + m) := by
  rw [mem_TestFn_iff] at hΦ ⊢
  have hQ_eq : (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ Q_mat D.G x) =
      fun x ↦ dotVec (splitVec (D.U_adelic_GL_A⁻¹.val.mulVec x)).1
        (splitVec (D.U_adelic_GL_A⁻¹.val.mulVec x)).2 := funext fun x ↦ by
    rw [← Q_mulVec_U_append D, append_splitVec, Matrix.mulVec_mulVec, D.U_adelic_GL_A.mul_inv,
      Matrix.one_mulVec]
  have hQ_cont : Continuous (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ Q_mat D.G x) := by
    rw [hQ_eq]; dsimp [dotVec, splitVec, Matrix.mulVec, dotProduct]; fun_prop
  have hχ : IsLocallyConstant (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_mat D.G x) : ℂ)) :=
    isLocallyConstant_finiteAdeleAddChar.comp_continuous (continuous_const.mul hQ_cont)
  exact ⟨hχ.mul hΦ.1, hΦ.2.mul_left⟩

/-- Pull back a function on `Fin (m + m) → 𝔸ᶠ` to `H^m`-coordinates via `D.U_adelic_GL_A`. -/
def toU (D : ThetaLatticeData m p F) (Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ Φ (D.U_adelic_GL_A.val.mulVec x)

/-- Push a function in `H^m`-coordinates back via `(D.U_adelic_GL_A)⁻¹`. -/
def fromU (D : ThetaLatticeData m p F) (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ Ψ (D.U_adelic_GL_A⁻¹.val.mulVec x)

@[simp]
theorem fromU_toU (D : ThetaLatticeData m p F) (Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    fromU D (toU D Φ) = Φ := funext fun x ↦ by
  simp [fromU, toU, Matrix.mulVec_mulVec]

@[simp]
theorem toU_fromU (D : ThetaLatticeData m p F) (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    toU D (fromU D Ψ) = Ψ := funext fun x ↦ by
  simp [fromU, toU, Matrix.mulVec_mulVec]

theorem toU_mem_TestFn (D : ThetaLatticeData m p F) {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΦ : Φ ∈ TestFn F (m + m)) : toU D Φ ∈ TestFn F (m + m) :=
  TestFn_precomp_GL D.U_adelic_GL_A hΦ

theorem fromU_mem_TestFn (D : ThetaLatticeData m p F) {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΨ : Ψ ∈ TestFn F (m + m)) : fromU D Ψ ∈ TestFn F (m + m) :=
  TestFn_precomp_GL D.U_adelic_GL_A⁻¹ hΨ

theorem mul_splitVec_mem_TestFn {f₁ f₂ : (Fin m → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hf₁ : f₁ ∈ TestFn F m) (hf₂ : f₂ ∈ TestFn F m) :
    (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ f₁ (splitVec x).1 * f₂ (splitVec x).2) ∈
      TestFn F (m + m) := by
  rw [mem_TestFn_iff] at hf₁ hf₂ ⊢
  have hs1 : Continuous (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ (splitVec x).1) := by
    dsimp [splitVec]; fun_prop
  have hs2 : Continuous (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ (splitVec x).2) := by
    dsimp [splitVec]; fun_prop
  refine ⟨(hf₁.1.comp_continuous hs1).mul (hf₂.1.comp_continuous hs2), ?_⟩
  let K : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) := Set.univ.pi <|
    Fin.addCases (fun j ↦ (fun u : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ u j) '' tsupport f₁)
      (fun j ↦ (fun u : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ u j) '' tsupport f₂)
  have hKc : IsCompact K := isCompact_univ_pi fun i ↦
    Fin.addCases (fun j ↦ by rw [Fin.addCases_left]; exact hf₁.2.isCompact.image (continuous_apply j))
      (fun j ↦ by rw [Fin.addCases_right]; exact hf₂.2.isCompact.image (continuous_apply j)) i
  refine HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have h1 : (splitVec x).1 ∈ tsupport f₁ :=
    subset_tsupport f₁ (Function.mem_support.mpr (left_ne_zero_of_mul hx))
  have h2 : (splitVec x).2 ∈ tsupport f₂ :=
    subset_tsupport f₂ (Function.mem_support.mpr (right_ne_zero_of_mul hx))
  intro i _
  exact Fin.addCases
    (fun j ↦ by dsimp only; rw [Fin.addCases_left]; exact ⟨(splitVec x).1, h1, rfl⟩)
    (fun j ↦ by dsimp only; rw [Fin.addCases_right]; exact ⟨(splitVec x).2, h2, rfl⟩) i

theorem append_slice_mem_TestFn {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F (m + m))
    (u₁ : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    (fun u₂ : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ Ψ (Fin.append u₁ u₂)) ∈ TestFn F m := by
  rw [mem_TestFn_iff] at hΨ ⊢
  have hcont : Continuous (fun u₂ : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ Fin.append u₁ u₂) :=
    continuous_pi fun i ↦ Fin.addCases
      (fun j ↦ by simp only [Fin.append_left]; exact continuous_const)
      (fun j ↦ by simp only [Fin.append_right]; exact continuous_apply j) i
  refine ⟨hΨ.1.comp_continuous hcont, ?_⟩
  let K : Set (Fin m → 𝔸ᶠ[𝓞 F, F]) := (fun x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] ↦ (splitVec x).2) '' tsupport Ψ
  have hKc : IsCompact K := hΨ.2.isCompact.image (by dsimp [splitVec]; fun_prop)
  refine HasCompactSupport.of_support_subset_isCompact hKc fun u₂ hu₂ ↦
    ⟨Fin.append u₁ u₂, subset_tsupport Ψ hu₂, by simp⟩

end Transport

section MeasureAndBlockMat

variable {F : Type} [Field F] [NumberField F]

/-- Homeomorphism `Fin.append : (Fin m → 𝔸ᶠ) × (Fin m → 𝔸ᶠ) ≃ₜ+ (Fin (m + m) → 𝔸ᶠ)`. -/
def appendHomeomorph (m : ℕ) :
    ((Fin m → 𝔸ᶠ[𝓞 F, F]) × (Fin m → 𝔸ᶠ[𝓞 F, F])) ≃ₜ+ (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) where
  toFun p := Fin.append p.1 p.2
  invFun x := splitVec x
  left_inv p := splitVec_append p.1 p.2
  right_inv x := append_splitVec x
  map_add' p q := (append_add p.1 p.2 q.1 q.2).symm
  continuous_toFun := continuous_pi fun i ↦ Fin.addCases
    (fun j ↦ by simp only [Fin.append_left]; exact (continuous_apply j).comp continuous_fst)
    (fun j ↦ by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd) i
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun j ↦ continuous_apply _) (continuous_pi fun j ↦ continuous_apply _)

theorem measurePreserving_append (m : ℕ) :
    MeasurePreserving (fun p : (Fin m → 𝔸ᶠ[𝓞 F, F]) × (Fin m → 𝔸ᶠ[𝓞 F, F]) ↦ Fin.append p.1 p.2)
      ((muVec F m).prod (muVec F m)) (muVec F (m + m)) := by
  let e := appendHomeomorph (F := F) m
  have hm : Measurable e := e.continuous.measurable
  refine ⟨hm, ?_⟩
  let ν : Measure (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) := Measure.map e ((muVec F m).prod (muVec F m))
  have : ν.IsAddLeftInvariant := ⟨fun g ↦ by
    rw [show ν = Measure.map e ((muVec F m).prod (muVec F m)) from rfl,
      Measure.map_map (measurable_const_add g) hm]
    have hcomp : ((fun x ↦ g + x) ∘ e) = e ∘ (fun p ↦ e.symm g + p) :=
      funext fun p ↦ by simp [map_add]
    rw [hcomp, ← Measure.map_map hm (measurable_const_add (e.symm g)),
      map_add_left_eq_self ((muVec F m).prod (muVec F m)) (e.symm g)]⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [Measure.map_apply hm hK.measurableSet]
    exact (e.toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top⟩
  have : ν.IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
    rw [Measure.map_apply hm hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero _ (hUne.preimage e.surjective)⟩
  have hHaar : ν.IsAddHaarMeasure := {}
  let O_2m : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :=
    Set.univ.pi fun _ ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  let O_m : Set (Fin m → 𝔸ᶠ[𝓞 F, F]) :=
    Set.univ.pi fun _ ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  have he : ∀ p, e p = Fin.append p.1 p.2 := fun _ ↦ rfl
  have hpre : e ⁻¹' O_2m = O_m ×ˢ O_m := by
    refine Set.ext fun p ↦ ?_
    simp only [Set.mem_preimage, Set.mem_prod, O_2m, O_m, Set.mem_pi, Set.mem_univ,
      forall_true_left, he]
    refine ⟨fun h ↦ ⟨fun j ↦ by simpa only [Fin.append_left] using h (Fin.castAdd m j),
        fun j ↦ by simpa only [Fin.append_right] using h (Fin.natAdd m j)⟩,
      fun h ↦ Fin.addCases (fun j ↦ by rw [Fin.append_left]; exact h.1 j)
        (fun j ↦ by rw [Fin.append_right]; exact h.2 j)⟩
  have hO2m_ms : MeasurableSet O_2m :=
    MeasurableSet.univ_pi fun _ ↦ (isClosed_integralAdeles (𝓞 F) F).measurableSet
  have hm_eq : ν O_2m = muVec F (m + m) O_2m := by
    rw [show ν = Measure.map e ((muVec F m).prod (muVec F m)) from rfl,
      Measure.map_apply hm hO2m_ms, hpre, Measure.prod_prod]
    simp [O_m, O_2m]
  exact isAddLeftInvariant_eq_of_apply_eq ν (muVec F (m + m))
    (by simp [O_2m]) (by simp [O_2m]) hm_eq

/-- `(m + m) × (m + m)` block matrix realizing `(u₁, u₂) ↦ [u₁, u₂] * M` in `H^m`-coordinates. -/
def sl2BlockMat (m : ℕ) (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Matrix (Fin (m + m)) (Fin (m + m)) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.of <| Fin.addCases
    (fun i ↦ Fin.addCases (fun j ↦ if i = j then M 0 0 else 0) (fun j ↦ if i = j then M 1 0 else 0))
    (fun i ↦ Fin.addCases (fun j ↦ if i = j then M 0 1 else 0) (fun j ↦ if i = j then M 1 1 else 0))

theorem sl2BlockMat_mulVec {m : ℕ} (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (u₁ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    (sl2BlockMat m M).mulVec (Fin.append u₁ u₂) =
      Fin.append (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) := by
  refine funext <| Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, sl2BlockMat, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, sl2BlockMat, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem sl2BlockMat_one (m : ℕ) : sl2BlockMat (F := F) m 1 = 1 := by
  refine Matrix.ext <| Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_))
    (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_))
  · simp only [sl2BlockMat, Matrix.of_apply, Fin.addCases_left, Matrix.one_apply, Fin.castAdd_inj,
      ↓reduceIte]
  · have hne : Fin.castAdd m i ≠ Fin.natAdd m j := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    simp only [sl2BlockMat, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
      Matrix.one_apply, hne, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, ite_self]
  · have hne : Fin.natAdd m i ≠ Fin.castAdd m j := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    simp only [sl2BlockMat, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
      Matrix.one_apply, hne, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, ite_self]
  · simp only [sl2BlockMat, Matrix.of_apply, Fin.addCases_right, Matrix.one_apply, Fin.natAdd_inj,
      ↓reduceIte]

theorem sl2BlockMat_mul {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    sl2BlockMat m (N * M) = sl2BlockMat m M * sl2BlockMat m N := by
  refine Matrix.ext fun i j ↦ ?_
  have hinj : Matrix.mulVec (sl2BlockMat m (N * M)) (Pi.single j 1) i =
      Matrix.mulVec (sl2BlockMat m M * sl2BlockMat m N) (Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec]
    have hsingle : Pi.single j (1 : 𝔸ᶠ[𝓞 F, F]) =
        Fin.append (splitVec (Pi.single j 1)).1 (splitVec (Pi.single j 1)).2 :=
      (append_splitVec _).symm
    rw [hsingle, sl2BlockMat_mulVec, sl2BlockMat_mulVec, sl2BlockMat_mulVec]
    congr 1
    · refine funext fun k ↦ ?_; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · refine funext fun k ↦ ?_; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  simpa [Matrix.mulVec_single] using hinj

end MeasureAndBlockMat

end Lib.HilbertModularForms.Silliman.ThetaGeneric
