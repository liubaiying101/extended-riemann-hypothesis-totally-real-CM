module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Group-theoretic helpers for the one-step uniformizer descent

Pure (topological) group theory and linear algebra consumed by `UniformizerStepLine`:
1. `isClosed_commutator_top_sup_closure`: for a closed normal finite-index subgroup `N` of a
   compact Hausdorff group `D`, the subgroup `⁅⊤, N⁆ ⊔ closure ⁅N, N⁆` is closed.
2. `isClosed_commutator_sup_of_commutator_le`: Schur's theorem (finite-index centre gives a finite
   commutator subgroup) applied to `D ⧸ K`.
3. `map_eq_one_of_mem_closure_commutator`: **topological commutator descent** for an abstract
   (possibly discontinuous) character `η : D →* M`.
4. `exists_char_of_stable_line`: the character by which a group acts on a stable line of `K'²`.
-/

@[expose] public section

noncomputable section

open scoped Matrix commutatorElement

namespace Lib.HilbertGalois.BaseChange

section UniformizerStepHelpers

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- For a closed normal finite-index subgroup `N` of a compact Hausdorff group `D`, the subgroup
`⁅⊤, N⁆ ⊔ closure ⁅N, N⁆` is closed (modulo `closure ⁅N, N⁆` it is a finite sum of the compact
images of the endomorphisms `n ↦ ⁅d, n⁆` of the compact abelian group `N / closure ⁅N, N⁆`). -/
theorem isClosed_commutator_top_sup_closure [CompactSpace D] [T2Space D]
    (N : Subgroup D) [N.Normal] [N.FiniteIndex] (hN : IsClosed (N : Set D)) :
    IsClosed ((⁅(⊤ : Subgroup D), N⁆ ⊔ (⁅N, N⁆ : Subgroup D).topologicalClosure : Subgroup D) :
      Set D) := by
  classical
  let C : Subgroup D := (⁅N, N⁆ : Subgroup D).topologicalClosure
  have : ⁅N, N⁆.Normal := Subgroup.commutator_normal N N
  have : C.Normal := Subgroup.is_normal_topologicalClosure _
  have : IsClosed (C : Set D) := Subgroup.isClosed_topologicalClosure _
  let q : D →* D ⧸ C := QuotientGroup.mk' C
  have hmul_comm_q : ∀ {u v : D}, u ∈ N → v ∈ N → q u * q v = q v * q u := by
    intro u v hu hv
    have huv : ⁅u, v⁆ ∈ C :=
      Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hu hv)
    have hq : q ⁅u, v⁆ = 1 := MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact huv)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq
    exact hq
  have hcomm_mem_N : ∀ (t : D) {n : D}, n ∈ N → ⁅t, n⁆ ∈ N := fun t n hn => by
    rw [commutatorElement_def]
    exact N.mul_mem (Subgroup.Normal.conj_mem n hn t) (N.inv_mem hn)
  have hcomm_mul : ∀ (t : D) {a b : D}, a ∈ N → b ∈ N →
      q ⁅t, a * b⁆ = q ⁅t, a⁆ * q ⁅t, b⁆ := by
    intro t a b ha hb
    have hba : q ⁅t, b⁆ * (q a)⁻¹ = (q a)⁻¹ * q ⁅t, b⁆ := by
      simpa [map_inv] using hmul_comm_q (hcomm_mem_N t hb) (N.inv_mem ha)
    simp only [map_commutatorElement, map_mul]
    calc
      ⁅q t, q a * q b⁆
          = q t * q a * (q t)⁻¹ * (q t * q b * (q t)⁻¹ * (q b)⁻¹) * (q a)⁻¹ := by
              simp [commutatorElement_def, mul_assoc]
      _ = q t * q a * (q t)⁻¹ * (q ⁅t, b⁆ * (q a)⁻¹) := by
              simp [commutatorElement_def, mul_assoc]
      _ = q t * q a * (q t)⁻¹ * ((q a)⁻¹ * q ⁅t, b⁆) := by
              rw [hba]
      _ = ⁅q t, q a⁆ * q ⁅t, b⁆ := by
              simp [commutatorElement_def, mul_assoc]
  have : Finite (D ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (D ⧸ N)
  let t : Fin k → D := fun j => (e.symm j).out
  let F : (Fin k → N) → D ⧸ C :=
    fun f => ((List.finRange k).map fun j => q ⁅t j, (f j : D)⁆).prod
  have hF_one : F 1 = 1 := by
    simp [F, commutatorElement_one_right]
  have hprod_mem_N : ∀ (ks : List (Fin k)) (g : Fin k → N),
      (ks.map fun j => ⁅t j, (g j : D)⁆).prod ∈ N := by
    intro ks g
    induction ks with
    | nil => simp
    | cons j ks ih => simpa using N.mul_mem (hcomm_mem_N (t j) (g j).2) ih
  have hprod_mul : ∀ (ks : List (Fin k)) (f g : Fin k → N),
      (ks.map fun j => q ⁅t j, ((f * g) j : D)⁆).prod =
        (ks.map fun j => q ⁅t j, (f j : D)⁆).prod * (ks.map fun j => q ⁅t j, (g j : D)⁆).prod := by
    intro ks f g
    induction ks with
    | nil => simp
    | cons j ks ih =>
      have hhead : q ⁅t j, ((f * g) j : D)⁆ = q ⁅t j, (f j : D)⁆ * q ⁅t j, (g j : D)⁆ :=
        hcomm_mul (t j) (f j).2 (g j).2
      rw [List.map_cons, List.prod_cons, hhead, ih]
      simp only [List.map_cons, List.prod_cons]
      have hcomm_tail : q ⁅t j, (g j : D)⁆ * (ks.map fun i => q ⁅t i, (f i : D)⁆).prod =
          (ks.map fun i => q ⁅t i, (f i : D)⁆).prod * q ⁅t j, (g j : D)⁆ := by
        have h1 : (ks.map fun i => q ⁅t i, (f i : D)⁆).prod =
            q (ks.map fun i => ⁅t i, (f i : D)⁆).prod := by
          rw [map_list_prod, List.map_map]
          rfl
        rw [h1]
        exact hmul_comm_q (hcomm_mem_N (t j) (g j).2) (hprod_mem_N ks f)
      calc
        q ⁅t j, (f j : D)⁆ * q ⁅t j, (g j : D)⁆ *
            ((ks.map fun i => q ⁅t i, (f i : D)⁆).prod *
              (ks.map fun i => q ⁅t i, (g i : D)⁆).prod)
            = q ⁅t j, (f j : D)⁆ *
                (q ⁅t j, (g j : D)⁆ * (ks.map fun i => q ⁅t i, (f i : D)⁆).prod) *
                (ks.map fun i => q ⁅t i, (g i : D)⁆).prod := by
                simp only [mul_assoc]
        _ = q ⁅t j, (f j : D)⁆ *
                ((ks.map fun i => q ⁅t i, (f i : D)⁆).prod * q ⁅t j, (g j : D)⁆) *
                (ks.map fun i => q ⁅t i, (g i : D)⁆).prod := by
                rw [hcomm_tail]
        _ = q ⁅t j, (f j : D)⁆ * (ks.map fun i => q ⁅t i, (f i : D)⁆).prod *
                (q ⁅t j, (g j : D)⁆ * (ks.map fun i => q ⁅t i, (g i : D)⁆).prod) := by
                simp only [mul_assoc]
  have hF_mul : ∀ f g : Fin k → N, F (f * g) = F f * F g := fun f g => hprod_mul _ f g
  have hF_inv : ∀ f : Fin k → N, (F f)⁻¹ = F f⁻¹ := fun f => by
    rw [eq_comm, eq_inv_iff_mul_eq_one, ← hF_mul, inv_mul_cancel, hF_one]
  let S : Subgroup (D ⧸ C) :=
    { carrier := Set.range F
      one_mem' := ⟨1, hF_one⟩
      mul_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f * g, hF_mul f g⟩
      inv_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨f⁻¹, (hF_inv f).symm⟩ }
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hF_cont : Continuous F := by
    refine continuous_list_prod (List.finRange k) fun j _ => ?_
    have hj : Continuous fun f : Fin k → N => (f j : D) :=
      continuous_subtypeVal.comp (continuous_apply j)
    simp only [commutatorElement_def, q, QuotientGroup.mk'_apply]
    exact QuotientGroup.continuous_mk.comp
      (((continuous_const.mul hj).mul continuous_const).mul hj.inv)
  have hS_closed : IsClosed (S : Set (D ⧸ C)) := (isCompact_range hF_cont).isClosed
  have hS_eq_map : S = ⁅(⊤ : Subgroup D), N⁆.map q := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      exact Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨⁅t j, (f j : D)⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (f j).2, rfl⟩
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro d _ n hn
      let j : Fin k := e (QuotientGroup.mk d)
      have htj : t j = (QuotientGroup.mk d : D ⧸ N).out := by simp [t, j]
      have hdm : (t j)⁻¹ * d ∈ N := by
        rw [htj, ← QuotientGroup.eq]
        exact Quotient.out_eq' _
      let m : D := (t j)⁻¹ * d
      have hd_eq : d = t j * m := by simp [m]
      have hcomm_eq : q ⁅d, n⁆ = q ⁅t j, n⁆ := by
        have hm_comm : q m * q n = q n * q m := hmul_comm_q hdm hn
        rw [hd_eq]
        simp only [map_mul, commutatorElement_def, mul_inv_rev]
        calc
          q (t j) * q m * q n * ((q m)⁻¹ * (q (t j))⁻¹) * (q n)⁻¹
              = q (t j) * (q m * q n) * (q m)⁻¹ * (q (t j))⁻¹ * (q n)⁻¹ := by
                  simp [mul_assoc]
          _ = q (t j) * (q n * q m) * (q m)⁻¹ * (q (t j))⁻¹ * (q n)⁻¹ := by
                  rw [hm_comm]
          _ = q (t j) * q n * (q (t j))⁻¹ * (q n)⁻¹ := by
                  simp [mul_assoc]
      let f : Fin k → N := fun i => if i = j then ⟨n, hn⟩ else 1
      have hFj : F f = q ⁅t j, n⁆ := by
        have hmem : j ∈ List.finRange k := List.mem_finRange j
        have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
        have hsplit : ∀ (ks : List (Fin k)), ks.Nodup →
            (ks.map fun i => q ⁅t i, (f i : D)⁆).prod =
              if j ∈ ks then q ⁅t j, n⁆ else 1 := by
          intro ks hnd
          induction ks with
          | nil => simp
          | cons i ks ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons, ih hnd.2]
            by_cases hij : i = j
            · subst hij
              simp [f, hnd.1]
            · have hji : j ≠ i := fun h => hij h.symm
              simp [f, hij, hji]
        simpa [F, hmem] using hsplit (List.finRange k) hnodup
      rw [Subgroup.mem_comap, hcomm_eq, ← hFj]
      exact ⟨f, rfl⟩
  have hpre : (⁅(⊤ : Subgroup D), N⁆ ⊔ C : Subgroup D) = Subgroup.comap q S := by
    rw [hS_eq_map, QuotientGroup.comap_map_mk', sup_comm]
  rw [hpre]
  exact hS_closed.preimage QuotientGroup.continuous_mk

/-- **Schur's theorem in `D ⧸ K`**: if `N` has finite index in `D` and `K` is a closed normal
subgroup containing `⁅⊤, N⁆`, then `D ⧸ K` has a finite-index centre, hence a finite commutator
subgroup, hence `commutator D ⊔ K` is closed in `D`. -/
theorem isClosed_commutator_sup_of_commutator_le (N K : Subgroup D) [N.FiniteIndex] [K.Normal]
    (hK : IsClosed (K : Set D)) (hNK : ⁅(⊤ : Subgroup D), N⁆ ≤ K) :
    IsClosed ((commutator D ⊔ K : Subgroup D) : Set D) := by
  let q : D →* D ⧸ K := QuotientGroup.mk' K
  have hN_le_center : N.map q ≤ Subgroup.center (D ⧸ K) := by
    rintro _ ⟨n, hn, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective K y
    have hcomm : ⁅d, n⁆ ∈ K := hNK (Subgroup.commutator_mem_commutator (Subgroup.mem_top d) hn)
    have hq : q ⁅d, n⁆ = 1 := MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hcomm)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq
    exact hq
  have : (N.map q).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective N (QuotientGroup.mk'_surjective K)
  have : (Subgroup.center (D ⧸ K)).FiniteIndex := Subgroup.finiteIndex_of_le hN_le_center
  let Z := Subgroup.center (D ⧸ K)
  have : Finite ((D ⧸ K) ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (commutatorSet (D ⧸ K)) := by
    let p := QuotientGroup.mk' Z
    have hsub : commutatorSet (D ⧸ K) ⊆
        Set.range (fun ab : ((D ⧸ K) ⧸ Z) × ((D ⧸ K) ⧸ Z) => ⁅ab.1.out, ab.2.out⁆) := by
      rintro _ ⟨x, y, rfl⟩
      refine ⟨(p x, p y), ?_⟩
      let x₀ := (p x).out
      let y₀ := (p y).out
      have hx : x₀⁻¹ * x ∈ Z := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq' (p x)
      have hy : y₀⁻¹ * y ∈ Z := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq' (p y)
      obtain ⟨z₁, hz₁_mem, hx_eq⟩ : ∃ z₁ ∈ Z, x = x₀ * z₁ := ⟨_, hx, by group⟩
      obtain ⟨z₂, hz₂_mem, hy_eq⟩ : ∃ z₂ ∈ Z, y = y₀ * z₂ := ⟨_, hy, by group⟩
      have hz₁ := Subgroup.mem_center_iff.mp hz₁_mem
      have hz₁_inv := Subgroup.mem_center_iff.mp (Z.inv_mem hz₁_mem)
      have hz₂ := Subgroup.mem_center_iff.mp hz₂_mem
      dsimp only [x₀, y₀] at hx_eq hy_eq ⊢
      conv_rhs => rw [hx_eq, hy_eq]
      simp only [commutatorElement_def, mul_inv_rev]
      have h1 : z₁ * y₀ = y₀ * z₁ := (hz₁ _).symm
      have h2 : z₂ * z₁⁻¹ = z₁⁻¹ * z₂ := hz₁_inv _
      have h3 : z₂ * x₀⁻¹ = x₀⁻¹ * z₂ := (hz₂ _).symm
      symm
      calc
        x₀ * z₁ * (y₀ * z₂) * (z₁⁻¹ * x₀⁻¹) * (z₂⁻¹ * y₀⁻¹)
            = x₀ * (z₁ * y₀) * (z₂ * z₁⁻¹) * x₀⁻¹ * z₂⁻¹ * y₀⁻¹ := by
                simp only [mul_assoc]
        _ = x₀ * (y₀ * z₁) * (z₁⁻¹ * z₂) * x₀⁻¹ * z₂⁻¹ * y₀⁻¹ := by
                rw [h1, h2]
        _ = x₀ * y₀ * (z₂ * x₀⁻¹) * z₂⁻¹ * y₀⁻¹ := by
                simp only [mul_assoc, mul_inv_cancel_left]
        _ = x₀ * y₀ * (x₀⁻¹ * z₂) * z₂⁻¹ * y₀⁻¹ := by
                rw [h3]
        _ = x₀ * y₀ * x₀⁻¹ * y₀⁻¹ := by
                simp only [mul_assoc, mul_inv_cancel_left]
    exact Set.Finite.to_subtype ((Set.finite_range _).subset hsub)
  have hcomm_fin : Set.Finite ((commutator (D ⧸ K) : Subgroup (D ⧸ K)) : Set (D ⧸ K)) :=
    Set.finite_coe_iff.mp (inferInstance : Finite (commutator (D ⧸ K)))
  have hcomm_closed : IsClosed ((commutator (D ⧸ K) : Subgroup (D ⧸ K)) : Set (D ⧸ K)) :=
    hcomm_fin.isClosed
  have hpre : (commutator D ⊔ K : Subgroup D) = Subgroup.comap q (commutator (D ⧸ K)) := by
    rw [← _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective K),
      QuotientGroup.comap_map_mk', sup_comm]
  rw [hpre]
  exact hcomm_closed.preimage QuotientGroup.continuous_mk

/-- **Topological commutator descent**: let `φ : D₁ →* D` be a continuous homomorphism from a
compact group onto a normal finite-index subgroup of a compact Hausdorff group `D`. An abstract
homomorphism `η : D →* M` to a commutative group which kills `φ (closure ⁅D₁, D₁⁆)` kills
`closure ⁅D, D⁆` (no continuity of `η` is needed). -/
theorem map_eq_one_of_mem_closure_commutator [CompactSpace D] [T2Space D]
    {D₁ M : Type*} [Group D₁] [TopologicalSpace D₁] [IsTopologicalGroup D₁] [CompactSpace D₁]
    [CommGroup M] (φ : D₁ →* D) (hφ : Continuous φ) (hφ_normal : φ.range.Normal)
    (hφ_fin : φ.range.FiniteIndex) (η : D →* M)
    (hη : ∀ t ∈ (commutator D₁).topologicalClosure, η (φ t) = 1) :
    ∀ t ∈ (commutator D).topologicalClosure, η t = 1 := by
  let N : Subgroup D := φ.range
  have hN_closed : IsClosed (N : Set D) := (isCompact_range hφ).isClosed
  let C : Subgroup D := (⁅N, N⁆ : Subgroup D).topologicalClosure
  let S : Subgroup D := (commutator D₁).topologicalClosure.map φ
  have hS_closed : IsClosed (S : Set D) := by
    have hcomp : IsCompact ((commutator D₁).topologicalClosure : Set D₁) :=
      (Subgroup.isClosed_topologicalClosure _).isCompact
    simpa [S] using (hcomp.image hφ).isClosed
  have hC_le_S : C ≤ S := by
    apply Subgroup.topologicalClosure_minimal
    · rw [← _root_.map_commutator_eq]
      exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)
    · exact hS_closed
  have hC_ker : C ≤ η.ker := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := hC_le_S hc
    exact hη t ht
  let K : Subgroup D := ⁅(⊤ : Subgroup D), N⁆ ⊔ C
  have : ⁅(⊤ : Subgroup D), N⁆.Normal := Subgroup.commutator_normal ⊤ N
  have : ⁅N, N⁆.Normal := Subgroup.commutator_normal N N
  have : C.Normal := Subgroup.is_normal_topologicalClosure _
  have : K.Normal := ⟨fun x hx g => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    simpa [mul_assoc] using Subgroup.mul_mem_sup
      (Subgroup.Normal.conj_mem y hy g)
      (Subgroup.Normal.conj_mem z hz g)⟩
  have hK_closed : IsClosed (K : Set D) := isClosed_commutator_top_sup_closure N hN_closed
  have hsup_closed : IsClosed ((commutator D ⊔ K : Subgroup D) : Set D) :=
    isClosed_commutator_sup_of_commutator_le N K hK_closed le_sup_left
  have hcomm_ker : commutator D ≤ η.ker := Group.Abelianization.commutator_le_ker η
  have hK_ker : K ≤ η.ker := by
    refine sup_le ?_ hC_ker
    exact le_trans (Subgroup.commutator_mono_right le_top) hcomm_ker
  have hclosure_le : (commutator D).topologicalClosure ≤ commutator D ⊔ K :=
    Subgroup.topologicalClosure_minimal _ le_sup_left hsup_closed
  intro t ht
  exact (sup_le hcomm_ker hK_ker) (hclosure_le ht)

/-- A group acting on `K'²` through `r : G →* GL₂(K')` and stabilising a line `V` acts on `V` by a
character `η : G →* K'ˣ`. -/
theorem exists_char_of_stable_line {G K' : Type*} [Group G] [Field K']
    (r : G →* GL (Fin 2) K') (V : Submodule K' (Fin 2 → K')) (hV : Module.finrank K' V = 1)
    (hstab : ∀ g : G, ∀ y ∈ V, (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ y ∈ V) :
    ∃ η : G →* K'ˣ, ∀ g : G, ∀ y ∈ V,
      (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ y = (η g : K') • y := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv_ne : (v₀ : Fin 2 → K') ≠ 0 := fun h => hv₀ (Subtype.ext h)
  have h_ex : ∀ g : G, ∃ c : K', c • (v₀ : Fin 2 → K') = (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ v₀ := by
    intro g
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hV hv₀ ⟨_, hstab g v₀.1 v₀.2⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  let c_of (g : G) : K' := (h_ex g).choose
  have hc_spec (g : G) : c_of g • (v₀ : Fin 2 → K') = (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ v₀ :=
    (h_ex g).choose_spec
  let η₀ : G →* K' :=
    { toFun := c_of
      map_one' := smul_left_injective K' hv_ne (by simp [hc_spec 1])
      map_mul' := fun g h => smul_left_injective K' hv_ne <| by
        calc
          c_of (g * h) • (v₀ : Fin 2 → K')
              = (r (g * h) : Matrix (Fin 2) (Fin 2) K') *ᵥ v₀ := hc_spec (g * h)
          _ = (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ ((r h : Matrix (Fin 2) (Fin 2) K') *ᵥ v₀) := by
                simp [map_mul, Matrix.mulVec_mulVec]
          _ = (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ (c_of h • (v₀ : Fin 2 → K')) := by
                rw [← hc_spec h]
          _ = c_of h • ((r g : Matrix (Fin 2) (Fin 2) K') *ᵥ v₀) := by
                rw [Matrix.mulVec_smul]
          _ = (c_of g * c_of h) • (v₀ : Fin 2 → K') := by
                rw [← hc_spec g, smul_smul, mul_comm] }
  let η : G →* K'ˣ :=
    { toFun := fun g => ⟨η₀ g, η₀ g⁻¹, by rw [← η₀.map_mul, mul_inv_cancel, η₀.map_one],
        by rw [← η₀.map_mul, inv_mul_cancel, η₀.map_one]⟩
      map_one' := Units.ext η₀.map_one
      map_mul' := fun g h => Units.ext (η₀.map_mul g h) }
  refine ⟨η, fun g y hy => ?_⟩
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hV hv₀ ⟨y, hy⟩
  have hy_eq : y = a • (v₀ : Fin 2 → K') := (congrArg Subtype.val ha).symm
  rw [hy_eq, Matrix.mulVec_smul, ← hc_spec g, smul_smul, smul_smul, mul_comm]
  rfl

end UniformizerStepHelpers

end Lib.HilbertGalois.BaseChange
