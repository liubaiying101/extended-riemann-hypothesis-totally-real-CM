module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Irreducibility on Finite-Index Subgroups (Dasgupta–Kakde Lemma 9.1)

Algebraic core of Dasgupta–Kakde (2023), Lemma 9.1 and Proposition 9.3:

* An irreducible `2`-dimensional representation `ρ : G →* GL₂(E)` over a field `E` with
  infinite projective image (`IsProjectivelyInfinite ρ`) that is not induced from an index-`2`
  subgroup (`¬ IsDihedralInduced ρ`) remains irreducible upon restriction to every finite-index
  subgroup `H ≤ G` (`irreducible_restrict_of_finiteIndex`);
* Clifford theory decomposition: normal-core reduction, distinct-eigenspace dichotomy, and
  index-`2` stabilizer extraction;
* Ordinary-weight criterion for `IsProjectivelyInfinite ρ` (`isProjectivelyInfinite_of_infinite_eigRatio`);
* B. H. Neumann's coset-avoidance lemma (`exists_mem_coset_not_mem_iUnion_of_infiniteIndex`),
  used in the group-theoretic avoidance step of Dasgupta–Kakde Proposition 9.3.
-/

@[expose] public section

noncomputable section

open Matrix Module Submodule

namespace Lib.BrumerStark.Ribet

section Definitions

variable {G E : Type*} [Group G] [Field E]

/-- A `2`-dimensional matrix representation `ρ : G →* GL₂(E)` is irreducible if `E²` has no
nontrivial `G`-invariant `E`-subspace. -/
def IsIrreducibleRep (ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ) : Prop :=
  ∀ W : Submodule E (Fin 2 → E),
    (∀ g : G, ∀ x ∈ W, (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤

/-- The stabilizer in `G` of an `E`-subspace `W ≤ (Fin 2 → E)` under `ρ`. -/
def subspaceStabilizer (ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ)
    (W : Submodule E (Fin 2 → E)) : Subgroup G where
  carrier := {g | ∀ x ∈ W, (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ x ∈ W}
  one_mem' := fun x hx ↦ by simpa using hx
  mul_mem' := fun {g h} hg hh x hx ↦ by
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    exact hg _ (hh x hx)
  inv_mem' := fun {g} hg x hx ↦ by
    let φ : W →ₗ[E] W :=
      { toFun := fun v ↦ ⟨(ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ v.1, hg v.1 v.2⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [Matrix.mulVec_add])
        map_smul' := fun c v ↦ Subtype.ext (by simp [Matrix.mulVec_smul]) }
    have hφ_inj : Function.Injective φ := fun u v huv ↦ by
      apply Subtype.ext
      have h1 : (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ u.1 =
          (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ v.1 := congrArg Subtype.val huv
      have h2 := congrArg ((ρ g⁻¹ : Matrix (Fin 2) (Fin 2) E) *ᵥ ·) h1
      simpa [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul] using h2
    have hφ_surj : Function.Surjective φ :=
      LinearMap.surjective_of_injective hφ_inj
    obtain ⟨w, hw⟩ := hφ_surj ⟨x, hx⟩
    have hw' : (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ w.1 = x := congrArg Subtype.val hw
    have hinv : (ρ g⁻¹ : Matrix (Fin 2) (Fin 2) E) *ᵥ x = w.1 := by
      rw [← hw', Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, Matrix.one_mulVec]
    rw [hinv]
    exact w.2

/-- `ρ` has infinite projective image: no finite-index normal subgroup of `G` acts on `E²` solely
by scalar matrices. -/
def IsProjectivelyInfinite (ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ) : Prop :=
  ∀ N : Subgroup G, N.Normal → N.FiniteIndex →
    ¬ ∀ n ∈ N, ∃ c : E, (ρ n : Matrix (Fin 2) (Fin 2) E) = c • 1

/-- `ρ` is dihedral / induced from an index-`2` subgroup: there exists a subgroup `K ≤ G` of
index `2` stabilizing a `1`-dimensional subspace `L ≤ E²` (which, together with its translate
by `g₀ ∉ K`, decomposes `E² = L ⊕ g₀ • L`). -/
def IsDihedralInduced (ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ) : Prop :=
  ∃ (K : Subgroup G) (L : Submodule E (Fin 2 → E)),
    K.index = 2 ∧ Module.finrank E L = 1 ∧ K ≤ subspaceStabilizer ρ L

end Definitions

section CliffordSublemmas

variable {G E : Type*} [Group G] [Field E]

private lemma ne_bot_and_ne_top_of_finrank_eq_one
    {L : Submodule E (Fin 2 → E)} (hL : Module.finrank E L = 1) : L ≠ ⊥ ∧ L ≠ ⊤ :=
  ⟨fun h ↦ by rw [h, finrank_bot] at hL; omega,
   fun h ↦ by have h2 : Module.finrank E (Fin 2 → E) = 2 := Module.finrank_fin_fun E; rw [h, finrank_top] at hL; omega⟩

private lemma map_toLin'_finrank (M : (Matrix (Fin 2) (Fin 2) E)ˣ) (L : Submodule E (Fin 2 → E)) :
    Module.finrank E (L.map (Matrix.toLin' (M : Matrix (Fin 2) (Fin 2) E))) = Module.finrank E L :=
  (Submodule.equivMapOfInjective _ (fun _ _ huv ↦ by
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using
      congrArg ((M⁻¹ : (Matrix (Fin 2) (Fin 2) E)ˣ) : Matrix (Fin 2) (Fin 2) E).mulVec huv) L).symm.finrank_eq

private lemma map_toLin'_mem_subspaceStabilizer {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ}
    {N : Subgroup G} (hN : N.Normal) {L : Submodule E (Fin 2 → E)}
    (hLN : N ≤ subspaceStabilizer ρ L) (g : G) :
    N ≤ subspaceStabilizer ρ (L.map (Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E))) := by
  rintro n hn _ ⟨w, hw, rfl⟩
  refine Submodule.mem_map.mpr ⟨(ρ (g⁻¹ * n * g) : Matrix (Fin 2) (Fin 2) E) *ᵥ w, hLN (hN.conj_mem' n hn g) w hw, ?_⟩
  simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_assoc]

private lemma mem_subspaceStabilizer_iff_map_eq {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ}
    {L : Submodule E (Fin 2 → E)} (g : G) :
    g ∈ subspaceStabilizer ρ L ↔ L.map (Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E)) = L :=
  ⟨fun hg ↦ Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨w, hw, rfl⟩; exact hg w hw) (by rw [map_toLin'_finrank]),
   fun h x hx ↦ h ▸ (Submodule.mem_map_of_mem hx : (Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E)) x ∈ _)⟩

private lemma eq_of_mem_of_finrank_one {W L : Submodule E (Fin 2 → E)}
    (hW : Module.finrank E W = 1) (hL : Module.finrank E L = 1)
    {v : Fin 2 → E} (hvW : v ∈ W) (hv0 : v ≠ 0) (hvL : v ∈ L) : W = L := by
  have hsp : W = Submodule.span E {v} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)) (by rw [hW, finrank_span_singleton hv0])).symm
  exact Submodule.eq_of_le_of_finrank_eq (hsp ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) (hW.trans hL.symm)

private lemma exists_char_of_finrank_eq_one {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ}
    {N : Subgroup G} {W : Submodule E (Fin 2 → E)} (hW : Module.finrank E W = 1)
    (hWN : N ≤ subspaceStabilizer ρ W) :
    ∃ α : N →* Eˣ, ∀ n : N, ∀ v ∈ W, (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v = (α n : E) • v := by
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_and_ne_top_of_finrank_eq_one hW).1
  have hsp : W = Submodule.span E {v₀} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)) (by rw [hW, finrank_span_singleton hv₀_ne])).symm
  have hspan : ∀ v ∈ W, ∃ c : E, c • v₀ = v := fun v hv ↦ Submodule.mem_span_singleton.mp (hsp ▸ hv)
  have huniq : ∀ a b : E, a • v₀ = b • v₀ → a = b := fun _ _ hab ↦ smul_left_injective E hv₀_ne hab
  choose coeff hcoeff using fun n : N ↦ hspan ((ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v₀) (hWN n.2 v₀ hv₀_mem)
  have hcoeff_ne : ∀ n : N, coeff n ≠ 0 := fun n h0 ↦ hv₀_ne <| by
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul] using
      congrArg ((ρ n⁻¹ : Matrix (Fin 2) (Fin 2) E) *ᵥ ·) (show (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v₀ = 0 from by rw [← hcoeff n, h0, zero_smul])
  refine ⟨{
    toFun := fun n ↦ Units.mk0 (coeff n) (hcoeff_ne n)
    map_one' := Units.ext (huniq _ 1 (by simpa using hcoeff 1))
    map_mul' := fun m n ↦ Units.ext (huniq _ (coeff m * coeff n) <| by
      simp only [Units.val_mk0]; have hmn := hcoeff (m * n)
      rwa [Subgroup.coe_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← hcoeff n, Matrix.mulVec_smul, ← hcoeff m, smul_smul, mul_comm (coeff n)] at hmn) },
    fun n v hv ↦ by obtain ⟨c, rfl⟩ := hspan v hv; rw [Matrix.mulVec_smul, ← hcoeff n, smul_comm]; rfl⟩

/-- **Sub-lemma 1 (Normal-core reduction):** if `ρ` becomes reducible on a finite-index subgroup
`H ≤ G`, then the normal core `N = H.normalCore` is normal of finite index in `G` and stabilizes
a `1`-dimensional subspace `L ≤ E²`. -/
theorem exists_normal_finiteIndex_line_of_reducible
    {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ} {H : Subgroup G} (hH : H.FiniteIndex)
    (hred : ¬ IsIrreducibleRep (ρ.comp H.subtype)) :
    ∃ (N : Subgroup G) (L : Submodule E (Fin 2 → E)),
      N.Normal ∧ N.FiniteIndex ∧ Module.finrank E L = 1 ∧ N ≤ subspaceStabilizer ρ L := by
  unfold IsIrreducibleRep at hred; push Not at hred
  obtain ⟨L, hL, hL_bot, hL_top⟩ := hred
  have hfin2 : Module.finrank E (Fin 2 → E) = 2 := Module.finrank_fin_fun E
  have hle : Module.finrank E L ≤ 2 := by simpa [hfin2] using Submodule.finrank_le L
  have hne0 : Module.finrank E L ≠ 0 := fun h ↦ hL_bot (Submodule.finrank_eq_zero.mp h)
  have hne2 : Module.finrank E L ≠ 2 := fun h ↦ hL_top (Submodule.eq_top_of_finrank_eq (h.trans hfin2.symm))
  exact ⟨H.normalCore, L, Subgroup.normalCore_normal H, inferInstance, by omega, fun n hn x hx ↦ hL ⟨n, Subgroup.normalCore_le H hn⟩ x hx⟩

/-- **Sub-lemma 2 (Clifford dichotomy on a normal subgroup):** if `ρ` is irreducible, `N ⊴ G`, and
`L` is a `1`-dimensional `N`-invariant subspace, then there exists `g₀ ∈ G` whose translate
`L' = ρ(g₀) • L` satisfies `L ⊓ L' = ⊥` and `L ⊔ L' = ⊤`, and `N` acts on `L` and `L'` via
characters `α₁, α₂ : N →* Eˣ`. If `α₁ = α₂`, then every `n ∈ N` acts by the scalar `α₁ n • 1`. -/
theorem clifford_dichotomy_of_normal_line
    {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ} (hirr : IsIrreducibleRep ρ)
    {N : Subgroup G} (hN : N.Normal) {L : Submodule E (Fin 2 → E)}
    (hL_dim : Module.finrank E L = 1) (hLN : N ≤ subspaceStabilizer ρ L) :
    ∃ (g₀ : G) (L' : Submodule E (Fin 2 → E)) (α₁ α₂ : N →* Eˣ),
      L' = L.map (Matrix.toLin' (ρ g₀ : Matrix (Fin 2) (Fin 2) E)) ∧
      L ⊓ L' = ⊥ ∧ L ⊔ L' = ⊤ ∧
      (∀ n : N, ∀ v ∈ L, (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v = (α₁ n : E) • v) ∧
      (∀ n : N, ∀ v ∈ L', (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v = (α₂ n : E) • v) ∧
      (α₁ = α₂ → ∀ n : N, (ρ n : Matrix (Fin 2) (Fin 2) E) = (α₁ n : E) • 1) := by
  have ⟨hbot, htop⟩ := ne_bot_and_ne_top_of_finrank_eq_one hL_dim
  have hnot_stab : ¬ ∀ g : G, ∀ x ∈ L, (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ x ∈ L := fun h ↦ by rcases hirr L h with rfl | rfl <;> contradiction
  push Not at hnot_stab; obtain ⟨g₀, x₀, hx₀_mem, hx₀_nmem⟩ := hnot_stab
  let L' := L.map (Matrix.toLin' (ρ g₀ : Matrix (Fin 2) (Fin 2) E))
  have hL'_dim : Module.finrank E L' = 1 := by rw [map_toLin'_finrank, hL_dim]
  have hL_ne_L' : L' ≠ L := fun h ↦ hx₀_nmem <| h ▸ (Submodule.mem_map_of_mem hx₀_mem : (Matrix.toLin' (ρ g₀ : Matrix (Fin 2) (Fin 2) E)) x₀ ∈ L')
  have hinf : L ⊓ L' = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have hle : Module.finrank E (L ⊓ L' : Submodule E (Fin 2 → E)) ≤ 1 := hL_dim ▸ Submodule.finrank_mono inf_le_left
    by_contra hne0; have heq1 : Module.finrank E (L ⊓ L' : Submodule E (Fin 2 → E)) = 1 := by omega
    exact hL_ne_L' ((Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans hL'_dim.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans hL_dim.symm)))
  have hsup : L ⊔ L' = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L L'; rw [hL_dim, hL'_dim, hinf, finrank_bot] at hadd
    have hfin2 : Module.finrank E (Fin 2 → E) = 2 := Module.finrank_fin_fun E; omega
  obtain ⟨α₁, hα₁⟩ := exists_char_of_finrank_eq_one hL_dim hLN
  obtain ⟨α₂, hα₂⟩ := exists_char_of_finrank_eq_one hL'_dim (map_toLin'_mem_subspaceStabilizer hN hLN g₀)
  refine ⟨g₀, L', α₁, α₂, rfl, hinf, hsup, hα₁, hα₂, fun hα n ↦ ?_⟩
  ext i j
  have hv : (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ (Pi.single j (1 : E)) = ((α₁ n : E) • (1 : Matrix (Fin 2) (Fin 2) E)) *ᵥ (Pi.single j (1 : E)) := by
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : Pi.single j (1 : E) ∈ L ⊔ L')
    rw [← hsum, Matrix.mulVec_add, hα₁ n v₁ hv₁, hα₂ n v₂ hv₂, hα, ← smul_add, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Matrix.mulVec_single] using congrFun hv i

/-- **Sub-lemma 3 (Distinct characters force index-`2` stabilizer):** in the setting of
`clifford_dichotomy_of_normal_line`, if `α₁ ≠ α₂`, then `L` and `L'` are the unique
`1`-dimensional `N`-invariant subspaces of `E²`, so `subspaceStabilizer ρ L` has index `2` in `G`
and `IsDihedralInduced ρ` holds. -/
theorem isDihedralInduced_of_distinct_normal_chars
    {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ} (hirr : IsIrreducibleRep ρ)
    {N : Subgroup G} (hN : N.Normal) {L L' : Submodule E (Fin 2 → E)}
    (hL_dim : Module.finrank E L = 1) (hL'_dim : Module.finrank E L' = 1)
    (hinf : L ⊓ L' = ⊥) (hsup : L ⊔ L' = ⊤)
    (α₁ α₂ : N →* Eˣ) (hne : α₁ ≠ α₂)
    (hα₁ : ∀ n : N, ∀ v ∈ L, (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v = (α₁ n : E) • v)
    (hα₂ : ∀ n : N, ∀ v ∈ L', (ρ n : Matrix (Fin 2) (Fin 2) E) *ᵥ v = (α₂ n : E) • v) :
    (subspaceStabilizer ρ L).index = 2 ∧ IsDihedralInduced ρ := by
  classical
  have hLN : N ≤ subspaceStabilizer ρ L := fun n hn v hv ↦ by rw [hα₁ ⟨n, hn⟩ v hv]; exact L.smul_mem _ hv
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : N, (α₁ n₀ : E) ≠ (α₂ n₀ : E) := by
    by_contra h; push Not at h; exact hne (MonoidHom.ext fun n ↦ Units.ext (h n))
  have hdich : ∀ g : G, L.map (Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E)) = L ∨
      L.map (Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E)) = L' := fun g ↦ by
    let W := L.map (Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E))
    have hW_dim : Module.finrank E W = 1 := by rw [map_toLin'_finrank, hL_dim]
    obtain ⟨β, hβ⟩ := exists_char_of_finrank_eq_one hW_dim (map_toLin'_mem_subspaceStabilizer hN hLN g)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_and_ne_top_of_finrank_eq_one hW_dim).1
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : v ∈ L ⊔ L')
    have hmul : (ρ n₀ : Matrix (Fin 2) (Fin 2) E) *ᵥ v = (β n₀ : E) • v := hβ n₀ v hv_mem
    rw [← hsum, Matrix.mulVec_add, hα₁ n₀ v₁ hv₁, hα₂ n₀ v₂ hv₂, smul_add] at hmul
    have hdiff : ((α₁ n₀ : E) - (β n₀ : E)) • v₁ = ((β n₀ : E) - (α₂ n₀ : E)) • v₂ := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm ((β n₀ : E) • v₂)]; exact hmul
    have hzero : ((α₁ n₀ : E) - (β n₀ : E)) • v₁ = 0 :=
      (Submodule.mem_bot E).mp (hinf ▸ (⟨L.smul_mem _ hv₁, hdiff ▸ L'.smul_mem _ hv₂⟩ : _ ∈ L ⊓ L'))
    rcases smul_eq_zero.mp hzero with h1 | rfl
    · rcases smul_eq_zero.mp (hdiff ▸ hzero) with h2 | rfl
      · exact False.elim (hn₀ ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2)))
      · rw [add_zero] at hsum; exact Or.inl (eq_of_mem_of_finrank_one hW_dim hL_dim hv_mem hv_ne (hsum ▸ hv₁))
    · rw [zero_add] at hsum; exact Or.inr (eq_of_mem_of_finrank_one hW_dim hL'_dim hv_mem hv_ne (hsum ▸ hv₂))
  let K := subspaceStabilizer ρ L
  have ⟨hbot, htop⟩ := ne_bot_and_ne_top_of_finrank_eq_one hL_dim
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, g₀ ∉ K := by by_contra h; push Not at h; rcases hirr L (fun g x hx ↦ h g x hx) with rfl | rfl <;> contradiction
  have hcoset : ∀ g₁ g₂ : G, g₁ ∉ K → g₂ ∉ K → g₁⁻¹ * g₂ ∈ K := fun g₁ g₂ hg₁ hg₂ ↦ by
    have hm₁ := (hdich g₁).resolve_left fun h ↦ hg₁ ((mem_subspaceStabilizer_iff_map_eq g₁).mpr h)
    have hm₂ := (hdich g₂).resolve_left fun h ↦ hg₂ ((mem_subspaceStabilizer_iff_map_eq g₂).mpr h)
    rw [mem_subspaceStabilizer_iff_map_eq, map_mul, Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp,
      hm₂, ← hm₁, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
  let e : G ⧸ K ≃ Bool :=
    { toFun := Quotient.lift (fun g ↦ decide (g ∈ K)) fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
        simp [(⟨fun h ↦ by simpa using K.mul_mem h hmem, fun h ↦ by simpa using K.mul_mem h (K.inv_mem hmem)⟩ : (g₁ ∈ K) ↔ (g₂ ∈ K))]
      invFun := fun b ↦ if b then QuotientGroup.mk 1 else QuotientGroup.mk g₀
      left_inv := Quotient.ind fun g ↦ by
        by_cases hg : g ∈ K
        · simpa [hg] using QuotientGroup.eq.mpr (by simpa using hg)
        · simpa [hg] using QuotientGroup.eq.mpr (hcoset g₀ g hg₀ hg)
      right_inv := fun b ↦ by cases b <;> simp [hg₀] }
  have hidx : K.index = 2 := by rw [Subgroup.index_eq_card, Nat.card_congr e]; simp
  exact ⟨hidx, ⟨K, L, hidx, hL_dim, le_rfl⟩⟩

/-- **Dasgupta–Kakde Lemma 9.1 (algebraic form):** an irreducible `2`-dimensional representation
with infinite projective image that is not dihedral-induced remains irreducible upon restriction
to every finite-index subgroup `H ≤ G`. -/
theorem irreducible_restrict_of_finiteIndex
    {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ}
    (hirr : IsIrreducibleRep ρ)
    (hinf : IsProjectivelyInfinite ρ)
    (hndih : ¬ IsDihedralInduced ρ)
    (H : Subgroup G) [H.FiniteIndex] :
    IsIrreducibleRep (ρ.comp H.subtype) := by
  by_contra hred
  obtain ⟨N, L, hN, hN_fin, hL_dim, hLN⟩ := exists_normal_finiteIndex_line_of_reducible inferInstance hred
  obtain ⟨g₀, L', α₁, α₂, hL', hinf_L, hsup_L, hα₁, hα₂, heq⟩ :=
    clifford_dichotomy_of_normal_line hirr hN hL_dim hLN
  by_cases hα : α₁ = α₂
  · exact hinf N hN hN_fin fun n hn ↦ ⟨α₁ ⟨n, hn⟩, heq hα ⟨n, hn⟩⟩
  · exact hndih (isDihedralInduced_of_distinct_normal_chars hirr hN hL_dim
      (by rw [hL', map_toLin'_finrank, hL_dim]) hinf_L hsup_L α₁ α₂ hα hα₁ hα₂).2

/-- Corollary for DK Proposition 9.3: under the hypotheses of `irreducible_restrict_of_finiteIndex`,
the stabilizer of every `1`-dimensional subspace `L ≤ E²` has infinite index in `G`. -/
theorem not_finiteIndex_subspaceStabilizer
    {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ}
    (hirr : IsIrreducibleRep ρ)
    (hinf : IsProjectivelyInfinite ρ)
    (hndih : ¬ IsDihedralInduced ρ)
    {L : Submodule E (Fin 2 → E)} (hL : Module.finrank E L = 1) :
    ¬ (subspaceStabilizer ρ L).FiniteIndex := by
  intro hfin
  have ⟨hbot, htop⟩ := ne_bot_and_ne_top_of_finrank_eq_one hL
  rcases irreducible_restrict_of_finiteIndex hirr hinf hndih (subspaceStabilizer ρ L)
    L (fun g x hx ↦ g.2 x hx) with rfl | rfl <;> contradiction

/-- **Ordinary-weight criterion for `IsProjectivelyInfinite`:** if there exists a subgroup `I ≤ G`
such that `ρ|_I` is upper-triangular with diagonal characters `χ₁, χ₂ : I →* Eˣ` whose ratio
`χ₁ * χ₂⁻¹` has infinite range (as holds on inertia `I_𝔭` for weight `k > 1` ordinary forms),
then `IsProjectivelyInfinite ρ`. -/
theorem isProjectivelyInfinite_of_infinite_eigRatio
    {ρ : G →* (Matrix (Fin 2) (Fin 2) E)ˣ} {I : Subgroup G}
    (Q : (Matrix (Fin 2) (Fin 2) E)ˣ) (χ₁ χ₂ : I →* Eˣ)
    (htri : ∀ g : I,
      (((Q⁻¹ : (Matrix (Fin 2) (Fin 2) E)ˣ) : Matrix (Fin 2) (Fin 2) E) *
          (ρ g : Matrix (Fin 2) (Fin 2) E) * Q) 0 0 = χ₁ g ∧
      (((Q⁻¹ : (Matrix (Fin 2) (Fin 2) E)ˣ) : Matrix (Fin 2) (Fin 2) E) *
          (ρ g : Matrix (Fin 2) (Fin 2) E) * Q) 1 1 = χ₂ g ∧
      (((Q⁻¹ : (Matrix (Fin 2) (Fin 2) E)ˣ) : Matrix (Fin 2) (Fin 2) E) *
          (ρ g : Matrix (Fin 2) (Fin 2) E) * Q) 1 0 = 0)
    (hratio : Set.Infinite (Set.range fun g : I ↦ (χ₁ g : E) * ((χ₂ g : E)⁻¹))) :
    IsProjectivelyInfinite ρ := by
  intro N hN hN_fin hscal
  let J : Subgroup I := N.comap I.subtype
  have hJ_quot_fin : Finite (I ⧸ J) := Subgroup.finite_quotient_of_finiteIndex
  have htriv : ∀ g ∈ J, χ₁ g * (χ₂ g)⁻¹ = 1 := fun g hg ↦ mul_inv_eq_one.mpr <| Units.ext <| by
    obtain ⟨c, hc⟩ := hscal g.1 hg
    have hconj : ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) E)ˣ) : Matrix (Fin 2) (Fin 2) E) *
        (ρ g : Matrix (Fin 2) (Fin 2) E) * Q = c • (1 : Matrix (Fin 2) (Fin 2) E) := by
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact (by have h := (htri g).1; rw [hconj] at h; simpa using h.symm : (χ₁ g : E) = c).trans
      (by have h := (htri g).2.1; rw [hconj] at h; simpa using h.symm : (χ₂ g : E) = c).symm
  let f : I ⧸ J → E := Quotient.lift (fun g : I ↦ (χ₁ g : E) * (χ₂ g : E)⁻¹) fun g₁ g₂ hrel ↦ by
    have h1 := htriv (g₁⁻¹ * g₂) (QuotientGroup.leftRel_apply.mp hrel)
    simp only [map_mul, map_inv] at h1
    simpa using congrArg Units.val (eq_of_mul_inv_eq_one
      (by simpa [mul_comm, mul_left_comm, mul_assoc, _root_.mul_inv_rev] using congrArg Inv.inv h1) :
      χ₁ g₁ * (χ₂ g₁)⁻¹ = χ₁ g₂ * (χ₂ g₂)⁻¹)
  exact hratio ((Set.finite_range f).subset (by rintro _ ⟨g, rfl⟩; exact ⟨QuotientGroup.mk g, rfl⟩))

end CliffordSublemmas

section CosetAvoidance

variable {G : Type*} [Group G]

open Classical in
private lemma neumann_coset_avoidance (H₀ : Subgroup G) [H₀.FiniteIndex] (τ₀ : G) :
    ∀ (n : ℕ) (S : Finset (G × Subgroup G)),
      (S.image Prod.snd).card ≤ n → (∀ p ∈ S, ¬ p.2.FiniteIndex) →
      ∃ τ : G, τ₀⁻¹ * τ ∈ H₀ ∧ ∀ p ∈ S, p.1⁻¹ * τ ∉ p.2
  | 0, S, hcard, _ => ⟨τ₀, by simp, fun p hp ↦ by
      have hS : S = ∅ := by simpa using Finset.image_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
      simp [hS] at hp⟩
  | n + 1, S, hcard, hK => by
    by_cases hle : (S.image Prod.snd).card ≤ n
    · exact neumann_coset_avoidance H₀ τ₀ n S hle hK
    obtain ⟨K₀, hK₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S.image Prod.snd).card)
    have hK₀_nfin : ¬ K₀.FiniteIndex := by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hK₀_mem; exact hK p hp
    let S₀ := S.filter (fun p ↦ p.2 = K₀); let S₁ := S.filter (fun p ↦ p.2 ≠ K₀)
    obtain ⟨x, hxH₀, hxK₀⟩ : ∃ x : G, τ₀⁻¹ * x ∈ H₀ ∧ ∀ p ∈ S₀, p.1⁻¹ * x ∉ K₀ := by
      by_contra! hcov
      have hH₀_fin : Finite (G ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
      refine hK₀_nfin (@Subgroup.finiteIndex_of_finite_quotient _ _ K₀
        (Finite.of_surjective (fun ⟨q, p⟩ ↦ QuotientGroup.mk (q.out * τ₀⁻¹ * p.1.1) : (G ⧸ H₀) × S₀ → G ⧸ K₀) fun qK ↦ by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qK
          let q := QuotientGroup.mk (s := H₀) g
          obtain ⟨p, hpS₀, hp_mem⟩ := hcov (τ₀ * (q.out⁻¹ * g)) (by simpa [mul_assoc] using QuotientGroup.eq.mp (Quotient.out_eq q))
          exact ⟨⟨q, ⟨p, hpS₀⟩⟩, QuotientGroup.eq.mpr (by simpa [mul_assoc] using hp_mem)⟩))
    let y : G × Subgroup G → G := fun p ↦ if h : ∃ z : G, τ₀⁻¹ * z ∈ H₀ ∧ p.1⁻¹ * z ∈ K₀ then h.choose else x
    let S₁' := S₁ ∪ S₀.biUnion (fun p ↦ S₁.image (fun q ↦ (y p * x⁻¹ * q.1, q.2)))
    have hS₁'_mem : ∀ r ∈ S₁', ¬ r.2.FiniteIndex ∧ r.2 ∈ (S.image Prod.snd).erase K₀ := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with hr₁ | hr₂
      · obtain ⟨hrS, hrne⟩ := Finset.mem_filter.mp hr₁
        exact ⟨hK r hrS, Finset.mem_erase.mpr ⟨hrne, Finset.mem_image.mpr ⟨r, hrS, rfl⟩⟩⟩
      · rcases Finset.mem_biUnion.mp hr₂ with ⟨_, _, hpq⟩; rcases Finset.mem_image.mp hpq with ⟨q, hq, rfl⟩
        obtain ⟨hqS, hqne⟩ := Finset.mem_filter.mp hq
        exact ⟨hK q hqS, Finset.mem_erase.mpr ⟨hqne, Finset.mem_image.mpr ⟨q, hqS, rfl⟩⟩⟩
    obtain ⟨τ, hτH₀, hτS₁'⟩ := neumann_coset_avoidance H₀ τ₀ n S₁'
      (by have := Finset.card_le_card (Finset.image_subset_iff.mpr fun r hr ↦ (hS₁'_mem r hr).2)
          rw [Finset.card_erase_of_mem hK₀_mem] at this; omega) (fun r hr ↦ (hS₁'_mem r hr).1)
    by_contra! hcov_all
    obtain ⟨p, hpS, hp_mem⟩ := hcov_all τ hτH₀
    have hpK₀ : p.2 = K₀ := by by_contra hne; exact hτS₁' p (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hne⟩)) hp_mem
    have hex : ∃ z : G, τ₀⁻¹ * z ∈ H₀ ∧ p.1⁻¹ * z ∈ K₀ := ⟨τ, hτH₀, hpK₀ ▸ hp_mem⟩
    have hy : τ₀⁻¹ * y p ∈ H₀ ∧ p.1⁻¹ * y p ∈ K₀ := by dsimp only [y]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
    let τ' := x * (y p)⁻¹ * τ
    obtain ⟨r, hrS, hr_mem⟩ := hcov_all τ' (by
      rw [show τ₀⁻¹ * τ' = (τ₀⁻¹ * x) * (τ₀⁻¹ * y p)⁻¹ * (τ₀⁻¹ * τ) by dsimp [τ']; group]
      exact H₀.mul_mem (H₀.mul_mem hxH₀ (H₀.inv_mem hy.1)) hτH₀)
    by_cases hrK₀ : r.2 = K₀
    · have hxτ' : x⁻¹ * τ' ∈ K₀ := by
        rw [show x⁻¹ * τ' = (p.1⁻¹ * y p)⁻¹ * (p.1⁻¹ * τ) by dsimp [τ']; group]; exact K₀.mul_mem (K₀.inv_mem hy.2) (hpK₀ ▸ hp_mem)
      exact hxK₀ r (Finset.mem_filter.mpr ⟨hrS, hrK₀⟩) <| by
        rw [show r.1⁻¹ * x = (r.1⁻¹ * τ') * (x⁻¹ * τ')⁻¹ by group]; exact K₀.mul_mem (hrK₀ ▸ hr_mem) (K₀.inv_mem hxτ')
    · exact hτS₁' (y p * x⁻¹ * r.1, r.2) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpS, hpK₀⟩, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrS, hrK₀⟩, rfl⟩⟩))
        (by dsimp [τ'] at hr_mem; simpa [mul_assoc] using hr_mem)

/-- **B. H. Neumann's lemma (coset-avoidance step for DK Proposition 9.3):** a left coset
`τ₀ • H₀` of a finite-index subgroup `H₀ ≤ G` cannot be covered by finitely many infinite-index
subgroups `K i ≤ G`; hence there exists `τ ∈ τ₀ • H₀` avoiding every `K i`. -/
theorem exists_mem_coset_not_mem_iUnion_of_infiniteIndex
    {H₀ : Subgroup G} [H₀.FiniteIndex] (τ₀ : G)
    {ι : Type*} [Finite ι] (K : ι → Subgroup G) (hK : ∀ i, ¬ (K i).FiniteIndex) :
    ∃ τ : G, τ₀⁻¹ * τ ∈ H₀ ∧ ∀ i, τ ∉ K i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let S : Finset (G × Subgroup G) := Finset.univ.image (fun i : ι ↦ ((1 : G), K i))
  obtain ⟨τ, hτH₀, hτS⟩ := neumann_coset_avoidance H₀ τ₀ (S.image Prod.snd).card S le_rfl
    (fun p hp ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hK i)
  exact ⟨τ, hτH₀, fun i hi ↦ hτS _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) (by simpa using hi)⟩

end CosetAvoidance

end Lib.BrumerStark.Ribet
