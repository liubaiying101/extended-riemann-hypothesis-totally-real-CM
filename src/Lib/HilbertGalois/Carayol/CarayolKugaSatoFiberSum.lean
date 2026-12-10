module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSumAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Group

/-!
# Fiber-Grouped Woods Hole Local Term on Orbit-Parametrized Covers (`CarayolKugaSatoFiberSum`)

Abstract (group-theoretic) form of the local fixed-point contribution `cls` / `h_maps` /
`h_fiber_sum` of `CarayolFiberCoincidencePkgE`:

* `CarayolOrbitCover`: complex points of a deep-level cover `W' → Y` are `pt (z, g, m)` modulo
  `(Γ, N, Λ)`, complex points of `Y` are `dat (z, g, m)` modulo `(Γ, K', Λ)`, and the level
  stabilizers act freely.
* `carayolOrbitClassSet_subset_coincidence`, `carayol_coincidence_mem_orbitClassSet`,
  `carayol_orbitClassSet_unique`: every coincidence point of a Hecke leg `u q` against the base leg
  `c` lies in exactly one orbit class `carayolOrbitClassSet`.
* `carayol_orbitCover_lattice_stable`: at a coincidence `c₀⁻¹ * ι o * c₀ * κ * h q ∈ K'`, the
  fiber map `ρ o z₀ ∘ M i` preserves the period lattice `Λ c₀ z₀` (well-definedness of the leg).
* `carayol_exists_cls_fiberSum`: existence of the class map `cls` with `cls y ∈ J₀` and
  `y ∈ carayolOrbitClassSet (cls y)` on coincidence points, and fiber sums
  `[K' : N] * ∏ i, relIndex * weight` over each class.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.HilbertGalois.Carayol

section FiberSum

/-- **Orbit-parametrized deep-level cover** (complex-point level): points of `W'` are
`pt (z, g, m)` with `pt a = pt b` iff `a, b` differ by `γ ∈ Γ`, `n ∈ N` and the period lattice;
points of `Y` are `dat (z, g, m)` with the same criterion at level `K' ≥ N`; and conjugated
level stabilizers in `Γ` act freely on `X`. -/
structure CarayolOrbitCover (Γ G X V W Y : Type*) [Group Γ] [Group G] [AddCommGroup V]
    (ν : ℕ) where
  ι : Γ →* G
  act : Γ → X → X
  act_one : ∀ z, act 1 z = z
  act_mul : ∀ γ₁ γ₂ z, act (γ₁ * γ₂) z = act γ₁ (act γ₂ z)
  K' : Subgroup G
  N : Subgroup G
  N_le : N ≤ K'
  Λ : G → X → AddSubgroup V
  ρ : Γ → X → V →+ V
  ρ_one : ∀ z v, ρ 1 z v = v
  Λ_K : ∀ g z, ∀ k ∈ K', Λ (g * k) z = Λ g z
  pt : X × G × (Fin ν → V) → W
  pt_surj : Function.Surjective pt
  pt_eq_iff : ∀ a b : X × G × (Fin ν → V), pt a = pt b ↔
    ∃ (γ : Γ) (n : G), n ∈ N ∧ act γ a.1 = b.1 ∧ ι γ * a.2.1 * n = b.2.1 ∧
      ∀ i, b.2.2 i - ρ γ a.1 (a.2.2 i) ∈ Λ b.2.1 b.1
  dat : X × G × (Fin ν → V) → Y
  dat_eq_iff : ∀ a b : X × G × (Fin ν → V), dat a = dat b ↔
    ∃ (γ : Γ) (k : G), k ∈ K' ∧ act γ a.1 = b.1 ∧ ι γ * a.2.1 * k = b.2.1 ∧
      ∀ i, b.2.2 i - ρ γ a.1 (a.2.2 i) ∈ Λ b.2.1 b.1
  free : ∀ (g : G) (γ : Γ) (z : X), g⁻¹ * ι γ * g ∈ K' → act γ z = z → γ = 1

variable {Γ G X V W Y Q J : Type*} [Group Γ] [Group G] [AddCommGroup V] {ν : ℕ}

private lemma stab_of_two {a b P S k₁ k₂ : G} (h₁ : a * S * k₁ = P) (h₂ : b * S * k₂ = P) :
    S⁻¹ * (b⁻¹ * a) * S = k₂ * k₁⁻¹ := by
  have ha : a = P * k₁⁻¹ * S⁻¹ := by rw [← h₁]; group
  have hb : b = P * k₂⁻¹ * S⁻¹ := by rw [← h₂]; group
  rw [ha, hb]; group

private lemma conj_coincidence {a d p s k : G} (hg : a * (d * p * s) * k = d * p) :
    d⁻¹ * a * d * (p * s) * k = p := by
  have ha : a = d * p * k⁻¹ * (d * p * s)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact hg
  rw [ha]; group

private lemma mem_of_coincidence {a p κ s k : G} (hg : a * (p * κ * s) * k = p * κ) :
    p⁻¹ * a * p * κ * s = κ * k⁻¹ := by
  have ha : a = p * κ * k⁻¹ * (p * κ * s)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact hg
  rw [ha]; group

/-- Every point of an orbit class is a coincidence point of the Hecke leg `u q` against `c`. -/
lemma carayolOrbitClassSet_subset_coincidence (C : CarayolOrbitCover Γ G X V W Y ν)
    (M : Fin ν → V →+ V) (h : Q → G) (β : Q →₀ ℂ) (c : W → Y) (u : Q → W → Y)
    (hc : ∀ a, c (C.pt a) = C.dat a)
    (hu : ∀ q a, u q (C.pt a) = C.dat (a.1, a.2.1 * h q, fun i ↦ M i (a.2.2 i)))
    {c₀ : G} {o : Γ} {z₀ : X} (hz₀ : C.act o z₀ = z₀) :
    carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β c₀ o z₀ (fun i ↦ (C.ρ o z₀).comp (M i)) ⊆
      {y | c y.2 = u y.1 y.2} := by
  rintro y ⟨κ, hκ, m, hy, hmem, hm⟩
  change c y.2 = u y.1 y.2
  rw [hy, hc, hu]
  refine ((C.dat_eq_iff _ _).mpr ⟨o, (c₀⁻¹ * C.ι o * c₀ * κ * h y.1)⁻¹ * κ,
    C.K'.mul_mem (C.K'.inv_mem hmem) hκ, hz₀, ?_, fun i ↦ ?_⟩).symm
  · change C.ι o * (c₀ * κ * h y.1) * ((c₀⁻¹ * C.ι o * c₀ * κ * h y.1)⁻¹ * κ) = c₀ * κ
    group
  · change m i - C.ρ o z₀ (M i (m i)) ∈ C.Λ (c₀ * κ) z₀
    rw [C.Λ_K c₀ z₀ κ hκ]; exact hm i

/-- Every coincidence point lies in the orbit class of some `j ∈ J₀`, provided `J₀` exhausts the
conjugacy classes of fixers meeting the Hecke support (`hsurj`). -/
lemma carayol_coincidence_mem_orbitClassSet (C : CarayolOrbitCover Γ G X V W Y ν)
    (M : Fin ν → V →+ V) (h : Q → G) (β : Q →₀ ℂ) (c : W → Y) (u : Q → W → Y)
    (hc : ∀ a, c (C.pt a) = C.dat a)
    (hu : ∀ q a, u q (C.pt a) = C.dat (a.1, a.2.1 * h q, fun i ↦ M i (a.2.2 i)))
    (J₀ : Finset J) (cJ : J → G) (oJ : J → Γ) (zJ : J → X)
    (hzJ_uniq : ∀ j ∈ J₀, ∀ z, C.act (oJ j) z = z → z = zJ j)
    (hsurj : ∀ (g : G) (z : X) (γ : Γ) (q : Q), q ∈ β.support → C.act γ z = z →
      (∃ k ∈ C.K', C.ι γ * (g * h q) * k = g) →
      ∃ j ∈ J₀, ∃ δ : Γ, ∃ κ ∈ C.K', g = C.ι δ * (cJ j * κ) ∧ δ⁻¹ * γ * δ = oJ j)
    {y : Σ _ : β.support, W} (hy : c y.2 = u y.1 y.2) :
    ∃ j ∈ J₀, y ∈ carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β (cJ j) (oJ j) (zJ j)
      (fun i ↦ (C.ρ (oJ j) (zJ j)).comp (M i)) := by
  obtain ⟨⟨z, g, m⟩, ha⟩ := C.pt_surj y.2
  have hy₀ := hy
  rw [← ha, hc, hu] at hy₀
  obtain ⟨γ, k, hk, hγz, hg, -⟩ := (C.dat_eq_iff _ _).mp hy₀.symm
  change C.act γ z = z at hγz
  change C.ι γ * (g * h y.1) * k = g at hg
  obtain ⟨j, hj, δ, κ, hκ, hgδ, hδ⟩ := hsurj g z γ y.1 y.1.2 hγz ⟨k, hk, hg⟩
  have hinv' (w : X) : C.act δ (C.act δ⁻¹ w) = w := by
    rw [← C.act_mul, mul_inv_cancel, C.act_one]
  have hoz' : C.act (oJ j) (C.act δ⁻¹ z) = C.act δ⁻¹ z := by
    rw [← hδ, C.act_mul, C.act_mul, hinv', hγz]
  have hz' : C.act δ⁻¹ z = zJ j := hzJ_uniq j hj _ hoz'
  have hoz : C.act (oJ j) (zJ j) = zJ j := hz' ▸ hoz'
  have hpt' : C.pt (z, g, m) = C.pt (zJ j, cJ j * κ, fun i ↦ C.ρ δ⁻¹ z (m i)) :=
    (C.pt_eq_iff _ _).mpr ⟨δ⁻¹, 1, C.N.one_mem, hz', by
      change C.ι δ⁻¹ * g * 1 = cJ j * κ
      rw [hgδ, map_inv]; group, fun i ↦ by
      change C.ρ δ⁻¹ z (m i) - C.ρ δ⁻¹ z (m i) ∈ _
      rw [sub_self]; exact zero_mem _⟩
  have hy' := hy
  rw [← ha, hpt', hc, hu] at hy'
  obtain ⟨γ₂, k₂, hk₂, hγ₂z, hg₂, hlat₂⟩ := (C.dat_eq_iff _ _).mp hy'.symm
  change C.act γ₂ (zJ j) = zJ j at hγ₂z
  change C.ι γ₂ * (cJ j * κ * h y.1) * k₂ = cJ j * κ at hg₂
  have hgo : C.ι (oJ j) * (cJ j * κ * h y.1) * k = cJ j * κ := by
    rw [hgδ] at hg
    rw [← hδ, map_mul, map_mul, map_inv]
    exact conj_coincidence hg
  have hγ₂ : γ₂ = oJ j := by
    have hstab : (cJ j * κ * h y.1)⁻¹ * C.ι ((oJ j)⁻¹ * γ₂) * (cJ j * κ * h y.1) ∈ C.K' := by
      rw [map_mul, map_inv, stab_of_two hg₂ hgo]
      exact C.K'.mul_mem hk (C.K'.inv_mem hk₂)
    have hoinv : C.act (oJ j)⁻¹ (zJ j) = zJ j := by
      calc C.act (oJ j)⁻¹ (zJ j) = C.act (oJ j)⁻¹ (C.act (oJ j) (zJ j)) := by rw [hoz]
        _ = zJ j := by rw [← C.act_mul, inv_mul_cancel, C.act_one]
    exact (inv_mul_eq_one.mp (C.free _ ((oJ j)⁻¹ * γ₂) (zJ j) hstab
      (by rw [C.act_mul, hγ₂z, hoinv]))).symm
  subst hγ₂
  refine ⟨j, hj, κ, hκ, fun i ↦ C.ρ δ⁻¹ z (m i), by rw [← ha, hpt'], ?_, fun i ↦ ?_⟩
  · rw [mem_of_coincidence hgo]; exact C.K'.mul_mem hκ (C.K'.inv_mem hk)
  · have hi := hlat₂ i
    change C.ρ δ⁻¹ z (m i) - C.ρ (oJ j) (zJ j) (M i (C.ρ δ⁻¹ z (m i))) ∈ C.Λ (cJ j * κ) (zJ j)
      at hi
    rw [C.Λ_K (cJ j) (zJ j) κ hκ] at hi
    exact hi

/-- Two orbit classes sharing a point have `Γ`-conjugate orbit representatives in the same
`K'`-component. -/
lemma carayol_orbitClassSet_unique (C : CarayolOrbitCover Γ G X V W Y ν)
    (h : Q → G) (β : Q →₀ ℂ)
    (hdeep : ∀ q ∈ β.support, ∀ n ∈ C.N, (h q)⁻¹ * n * h q ∈ C.K')
    {c₁ c₂ : G} {o₁ o₂ : Γ} {z₁ z₂ : X} {A₁ A₂ : Fin ν → V →+ V}
    (hz₁ : C.act o₁ z₁ = z₁) (hz₂ : C.act o₂ z₂ = z₂) {y : Σ _ : β.support, W}
    (hy₁ : y ∈ carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β c₁ o₁ z₁ A₁)
    (hy₂ : y ∈ carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β c₂ o₂ z₂ A₂) :
    ∃ γ : Γ, (∃ κ ∈ C.K', ∃ κ' ∈ C.K', C.ι γ * c₁ * κ = c₂ * κ') ∧ γ * o₁ * γ⁻¹ = o₂ := by
  obtain ⟨κ, hκ, m, hy, hmem, -⟩ := hy₁
  obtain ⟨κ', hκ', m', hy', hmem', -⟩ := hy₂
  obtain ⟨γ, n, hn, hγz, hg, -⟩ := (C.pt_eq_iff _ _).mp (hy.symm.trans hy')
  change C.act γ z₁ = z₂ at hγz
  change C.ι γ * (c₁ * κ) * n = c₂ * κ' at hg
  refine ⟨γ, ⟨κ * n, C.K'.mul_mem hκ (C.N_le hn), κ', hκ', by rw [← hg]; group⟩, ?_⟩
  have hγinv : C.act γ⁻¹ z₂ = z₁ := by rw [← hγz, ← C.act_mul, inv_mul_cancel, C.act_one]
  have ho₂inv : C.act o₂⁻¹ z₂ = z₂ := by
    calc C.act o₂⁻¹ z₂ = C.act o₂⁻¹ (C.act o₂ z₂) := by rw [hz₂]
      _ = z₂ := by rw [← C.act_mul, inv_mul_cancel, C.act_one]
  have hfixz : C.act (o₂⁻¹ * (γ * o₁ * γ⁻¹)) z₂ = z₂ := by
    rw [C.act_mul, C.act_mul, C.act_mul, hγinv, hz₁, hγz, ho₂inv]
  have hc₂ : c₂ = C.ι γ * (c₁ * κ) * n * κ'⁻¹ := eq_mul_inv_of_mul_eq hg.symm
  have hstab : (c₂ * κ' * h y.1)⁻¹ * C.ι (o₂⁻¹ * (γ * o₁ * γ⁻¹)) * (c₂ * κ' * h y.1) ∈ C.K' := by
    have hrw : (c₂ * κ' * h y.1)⁻¹ * C.ι (o₂⁻¹ * (γ * o₁ * γ⁻¹)) * (c₂ * κ' * h y.1) =
        (c₂⁻¹ * C.ι o₂ * c₂ * κ' * h y.1)⁻¹ * κ' * n⁻¹ * κ⁻¹ *
          (c₁⁻¹ * C.ι o₁ * c₁ * κ * h y.1) * ((h y.1)⁻¹ * n * h y.1) := by
      simp only [map_mul, map_inv, hc₂]; group
    rw [hrw]
    exact C.K'.mul_mem (C.K'.mul_mem (C.K'.mul_mem (C.K'.mul_mem (C.K'.mul_mem
      (C.K'.inv_mem hmem') hκ') (C.K'.inv_mem (C.N_le hn))) (C.K'.inv_mem hκ)) hmem)
      (hdeep _ y.1.2 n hn)
  exact (inv_mul_eq_one.mp (C.free _ _ z₂ hstab hfixz)).symm

private lemma conj_eq_inv_of_mul {a P k : G} (h : a * P * k = P) : P⁻¹ * a * P = k⁻¹ := by
  have ha : a = P * k⁻¹ * P⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact h
  rw [ha]; group

private lemma conj_eq_inv_of_mul' {a b P k : G} (h : a * P * k = b * P) :
    P⁻¹ * (b⁻¹ * a) * P = k⁻¹ := by
  have ha : a = b * P * k⁻¹ * P⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]; exact h
  rw [ha]; group

/-- **Lattice stability from well-definedness of the Hecke leg.** If `(c₀, o, z₀)` carries a
coincidence `c₀⁻¹ * ι o * c₀ * κ * h q ∈ K'` (`κ ∈ K'`), then `ρ o z₀ ∘ M i` maps the period
lattice `Λ c₀ z₀` into itself. -/
theorem carayol_orbitCover_lattice_stable (C : CarayolOrbitCover Γ G X V W Y ν)
    (M : Fin ν → V →+ V) (h : Q → G) (u : Q → W → Y)
    (hu : ∀ q a, u q (C.pt a) = C.dat (a.1, a.2.1 * h q, fun i ↦ M i (a.2.2 i)))
    {c₀ : G} {o : Γ} {z₀ : X} (hz₀ : C.act o z₀ = z₀) {q : Q} {κ : G} (hκ : κ ∈ C.K')
    (hmem : c₀⁻¹ * C.ι o * c₀ * κ * h q ∈ C.K') (i : Fin ν) :
    C.Λ c₀ z₀ ≤ (C.Λ c₀ z₀).comap ((C.ρ o z₀).comp (M i)) := by
  intro ℓ hℓ
  change C.ρ o z₀ (M i ℓ) ∈ C.Λ c₀ z₀
  have hΛg : C.Λ (c₀ * κ) z₀ = C.Λ c₀ z₀ := C.Λ_K c₀ z₀ κ hκ
  have hsingle (w : V) (L : AddSubgroup V) (hw : w ∈ L) (i' : Fin ν) :
      (Pi.single i w : Fin ν → V) i' ∈ L := by
    by_cases hi : i' = i
    · subst hi; rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact zero_mem _
  -- Step 1: `M i ℓ ∈ Λ (c₀ * κ * h q) z₀`.
  have h1 : M i ℓ ∈ C.Λ (c₀ * κ * h q) z₀ := by
    have hpt : C.pt (z₀, c₀ * κ, (0 : Fin ν → V)) = C.pt (z₀, c₀ * κ, Pi.single i ℓ) :=
      (C.pt_eq_iff _ _).mpr ⟨1, 1, C.N.one_mem, C.act_one z₀, by simp, fun i' ↦ by
        change (Pi.single i ℓ : Fin ν → V) i' - C.ρ 1 z₀ ((0 : Fin ν → V) i') ∈ C.Λ (c₀ * κ) z₀
        rw [C.ρ_one, Pi.zero_apply, sub_zero, hΛg]
        exact hsingle ℓ _ hℓ i'⟩
    have hdat := congrArg (u q) hpt
    rw [hu, hu] at hdat
    obtain ⟨γ, k, hk, hγz, hγg, hlat⟩ := (C.dat_eq_iff _ _).mp hdat
    change C.act γ z₀ = z₀ at hγz
    change C.ι γ * (c₀ * κ * h q) * k = c₀ * κ * h q at hγg
    obtain rfl : γ = 1 := C.free (c₀ * κ * h q) γ z₀
      (by rw [conj_eq_inv_of_mul hγg]; exact C.K'.inv_mem hk) hγz
    have hi := hlat i
    change M i ((Pi.single i ℓ : Fin ν → V) i) - C.ρ 1 z₀ (M i ((0 : Fin ν → V) i)) ∈
      C.Λ (c₀ * κ * h q) z₀ at hi
    rwa [Pi.single_eq_same, Pi.zero_apply, map_zero, C.ρ_one, sub_zero] at hi
  -- Step 2: `ρ o z₀ (M i ℓ) ∈ Λ (ι o * (c₀ * κ * h q)) z₀`.
  have hd1 : C.dat (z₀, c₀ * κ * h q, Pi.single i (M i ℓ)) =
      C.dat (z₀, c₀ * κ * h q, (0 : Fin ν → V)) :=
    (C.dat_eq_iff _ _).mpr ⟨1, 1, C.K'.one_mem, C.act_one z₀, by simp, fun i' ↦ by
      change (0 : Fin ν → V) i' - C.ρ 1 z₀ ((Pi.single i (M i ℓ) : Fin ν → V) i') ∈
        C.Λ (c₀ * κ * h q) z₀
      rw [C.ρ_one, Pi.zero_apply, zero_sub]
      exact neg_mem (hsingle _ _ h1 i')⟩
  have hd2 : C.dat (z₀, c₀ * κ * h q, (0 : Fin ν → V)) =
      C.dat (z₀, C.ι o * (c₀ * κ * h q), (0 : Fin ν → V)) :=
    (C.dat_eq_iff _ _).mpr ⟨o, 1, C.K'.one_mem, hz₀, mul_one _, fun i' ↦ by
      change (0 : Fin ν → V) i' - C.ρ o z₀ ((0 : Fin ν → V) i') ∈ _
      rw [Pi.zero_apply, map_zero, sub_zero]
      exact zero_mem _⟩
  obtain ⟨γ, k, hk, hγz, hγg, hlat⟩ := (C.dat_eq_iff _ _).mp (hd1.trans hd2)
  change C.act γ z₀ = z₀ at hγz
  change C.ι γ * (c₀ * κ * h q) * k = C.ι o * (c₀ * κ * h q) at hγg
  have hoinv : C.act o⁻¹ z₀ = z₀ := by
    calc C.act o⁻¹ z₀ = C.act o⁻¹ (C.act o z₀) := by rw [hz₀]
      _ = z₀ := by rw [← C.act_mul, inv_mul_cancel, C.act_one]
  have hγo : o⁻¹ * γ = 1 := C.free (c₀ * κ * h q) (o⁻¹ * γ) z₀
    (by rw [map_mul, map_inv, conj_eq_inv_of_mul' hγg]; exact C.K'.inv_mem hk)
    (by rw [C.act_mul, hγz, hoinv])
  obtain rfl : γ = o := (inv_mul_eq_one.mp hγo).symm
  have hi := hlat i
  change (0 : Fin ν → V) i - C.ρ γ z₀ ((Pi.single i (M i ℓ) : Fin ν → V) i) ∈
    C.Λ (C.ι γ * (c₀ * κ * h q)) z₀ at hi
  rw [Pi.zero_apply, zero_sub, Pi.single_eq_same, neg_mem_iff] at hi
  have hrw : C.ι γ * (c₀ * κ * h q) = c₀ * (c₀⁻¹ * C.ι γ * c₀ * κ * h q) := by group
  rwa [hrw, C.Λ_K c₀ z₀ _ hmem] at hi

/-- The abstract Hecke weight vanishes at `c₀⁻¹ * ι o * c₀` if no coincidence
`c₀⁻¹ * ι o * c₀ * κ * h q ∈ K'` with `q ∈ β.support`, `κ ∈ K'` exists. -/
lemma carayolAbstractHeckeWeight_eq_zero_of_not_meets (K' : Subgroup G) (h : Q → G) (β : Q →₀ ℂ)
    (x : G) (hm : ¬ ∃ q ∈ β.support, ∃ κ ∈ K', x * κ * h q ∈ K') :
    carayolAbstractHeckeWeight K' h β x = 0 :=
  Finset.sum_eq_zero fun q hq ↦ ite_eq_right fun hmem ↦
    hm ⟨q, hq, 1, K'.one_mem, by rwa [mul_one]⟩

/-- **Class map and fiber-grouped local terms.** On an orbit-parametrized cover whose elliptic
orbit data `(cJ, oJ, zJ)` over `J₀` exhaust (`hsurj`) and separate (`hinj`) the coincidences of
the Hecke kernel `(β, h)`, there is a class map `cls` sending coincidence points into `J₀` whose
`β`-weighted fibers have sum `[K' : N] * (∏ i, relIndex) * weight ((cJ j)⁻¹ * ι (oJ j) * cJ j)`. -/
theorem carayol_exists_cls_fiberSum (C : CarayolOrbitCover Γ G X V W Y ν)
    [Finite (C.K' ⧸ C.N.subgroupOf C.K')] [Nonempty J]
    (M : Fin ν → V →+ V) (h : Q → G) (β : Q →₀ ℂ) (c : W → Y) (u : Q → W → Y)
    (hc : ∀ a, c (C.pt a) = C.dat a)
    (hu : ∀ q a, u q (C.pt a) = C.dat (a.1, a.2.1 * h q, fun i ↦ M i (a.2.2 i)))
    (hdeep : ∀ q ∈ β.support, ∀ n ∈ C.N, (h q)⁻¹ * n * h q ∈ C.K')
    (hW : ∀ x, ∀ k ∈ C.K',
      carayolAbstractHeckeWeight C.K' h β (x * k) = carayolAbstractHeckeWeight C.K' h β x)
    (J₀ : Finset J) (cJ : J → G) (oJ : J → Γ) (zJ : J → X)
    (hzJ : ∀ j ∈ J₀, C.act (oJ j) (zJ j) = zJ j)
    (hzJ_uniq : ∀ j ∈ J₀, ∀ z, C.act (oJ j) z = z → z = zJ j)
    (hsurj : ∀ (g : G) (z : X) (γ : Γ) (q : Q), q ∈ β.support → C.act γ z = z →
      (∃ k ∈ C.K', C.ι γ * (g * h q) * k = g) →
      ∃ j ∈ J₀, ∃ δ : Γ, ∃ κ ∈ C.K', g = C.ι δ * (cJ j * κ) ∧ δ⁻¹ * γ * δ = oJ j)
    (hinj : ∀ j ∈ J₀, ∀ j' ∈ J₀, ∀ γ : Γ,
      (∃ κ ∈ C.K', ∃ κ' ∈ C.K', C.ι γ * cJ j * κ = cJ j' * κ') →
      γ * oJ j * γ⁻¹ = oJ j' → j = j')
    (hfix : ∀ j ∈ J₀,
      (∃ q ∈ β.support, ∃ κ ∈ C.K', (cJ j)⁻¹ * C.ι (oJ j) * cJ j * κ * h q ∈ C.K') →
      (∏ i, (C.Λ (cJ j) (zJ j)).relIndex ((C.Λ (cJ j) (zJ j)).comap
        (AddMonoidHom.id V - (C.ρ (oJ j) (zJ j)).comp (M i)))) ≠ 0) :
    ∃ cls : (Σ _ : β.support, W) → J,
      (∀ y ∈ {y : Σ _ : β.support, W | c y.2 = u y.1 y.2}, cls y ∈ J₀ ∧
        y ∈ carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β (cJ (cls y)) (oJ (cls y)) (zJ (cls y))
          (fun i ↦ (C.ρ (oJ (cls y)) (zJ (cls y))).comp (M i))) ∧
      ∀ j ∈ J₀, ∑ᶠ y ∈ {y : Σ _ : β.support, W | c y.2 = u y.1 y.2 ∧ cls y = j}, β y.1 =
        (Nat.card (C.K' ⧸ C.N.subgroupOf C.K') : ℂ) *
          ((∏ i, (C.Λ (cJ j) (zJ j)).relIndex ((C.Λ (cJ j) (zJ j)).comap
            (AddMonoidHom.id V - (C.ρ (oJ j) (zJ j)).comp (M i))) : ℕ) : ℂ) *
          carayolAbstractHeckeWeight C.K' h β ((cJ j)⁻¹ * C.ι (oJ j) * cJ j) := by
  let S (j : J) : Set (Σ _ : β.support, W) :=
    carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β (cJ j) (oJ j) (zJ j)
      (fun i ↦ (C.ρ (oJ j) (zJ j)).comp (M i))
  let cls : (Σ _ : β.support, W) → J := fun y ↦
    if hy : ∃ j ∈ J₀, y ∈ S j then hy.choose else Classical.arbitrary J
  have hcls_spec (y : Σ _ : β.support, W) (hy : ∃ j ∈ J₀, y ∈ S j) :
      cls y ∈ J₀ ∧ y ∈ S (cls y) := by
    simp only [cls, hy, ↓reduceDIte]; exact hy.choose_spec
  have hex (y : Σ _ : β.support, W) (hy : c y.2 = u y.1 y.2) : ∃ j ∈ J₀, y ∈ S j :=
    carayol_coincidence_mem_orbitClassSet C M h β c u hc hu J₀ cJ oJ zJ hzJ_uniq hsurj hy
  have huniq (y : Σ _ : β.support, W) (j : J) (hj : j ∈ J₀) (j' : J) (hj' : j' ∈ J₀)
      (h1 : y ∈ S j) (h2 : y ∈ S j') : j = j' := by
    obtain ⟨γ, hγ, hconj⟩ := carayol_orbitClassSet_unique C h β hdeep (hzJ j hj) (hzJ j' hj') h1 h2
    exact hinj j hj j' hj' γ hγ hconj
  refine ⟨cls, fun y hy ↦ hcls_spec y (hex y hy), fun j hj ↦ ?_⟩
  have hset : {y : Σ _ : β.support, W | c y.2 = u y.1 y.2 ∧ cls y = j} = S j := by
    ext y
    constructor
    · rintro ⟨hy, rfl⟩
      exact (hcls_spec y (hex y hy)).2
    · intro hyS
      have hyex : ∃ j ∈ J₀, y ∈ S j := ⟨j, hj, hyS⟩
      exact ⟨carayolOrbitClassSet_subset_coincidence C M h β c u hc hu (hzJ j hj) hyS,
        huniq y _ (hcls_spec y hyex).1 j hj (hcls_spec y hyex).2 hyS⟩
  rw [hset]
  by_cases hm : ∃ q ∈ β.support, ∃ κ ∈ C.K', (cJ j)⁻¹ * C.ι (oJ j) * cJ j * κ * h q ∈ C.K'
  · obtain ⟨q, hq, κ, hκ, hmem⟩ := hm
    exact carayol_fiberSum_of_orbit_parametrization C.ι C.act C.act_one C.K' C.N C.N_le C.Λ C.ρ
      C.pt C.pt_eq_iff C.ρ_one C.Λ_K h β hdeep hW (cJ j) (oJ j) (zJ j) _
      (carayol_orbitCover_lattice_stable C M h u hu (hzJ j hj) hκ hmem)
      (fun γ ↦ C.free (cJ j) γ (zJ j)) (hfix j hj ⟨q, hq, κ, hκ, hmem⟩)
  · have hS : S j = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
      obtain ⟨κ, hκ, m, -, hmem, -⟩ := hy
      exact hm ⟨y.1, y.1.2, κ, hκ, hmem⟩
    rw [hS, carayolAbstractHeckeWeight_eq_zero_of_not_meets C.K' h β _ hm, mul_zero]
    exact finsum_mem_empty

end FiberSum

end Lib.HilbertGalois.Carayol
