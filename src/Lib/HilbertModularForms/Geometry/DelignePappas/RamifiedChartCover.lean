module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelPoints
public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartShift
import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartRingEquiv
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Affine Open Cover of `dpLocalModel R (AdjoinRoot E) e` by `(r, s)`-Charts

Proves:
* `span_pow_finrank`: the Krylov basis lemma over a field `K` for a 2-generated `K[T]`-module;
* `exists_mem_dpChart_of_field`: every field-valued `DPPoint` lies in one of the `e + 1` charts
  `dpChartVec hE hdeg r (e - r)`;
* `exists_affineOpenCover_dpLocalModel_adjoinRoot`: the `e + 1` affine charts
  `Spec (DPChartRing E r (e - r))` (`0 ≤ r ≤ e`) form an affine open cover of
  `dpLocalModel R (AdjoinRoot E) e` over `Spec R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

private lemma span_pow_finrank_single {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (v : V) :
    let W := Submodule.span K (Set.range fun n : ℕ ↦ (f ^ n) v)
    W = Submodule.span K (Set.range fun i : Fin (Module.finrank K W) ↦ (f ^ i.val) v) := by
  intro W
  let m := Module.finrank K W
  let S (k : ℕ) : Submodule K V := Submodule.span K (Set.range fun i : Fin k ↦ (f ^ i.val) v)
  have hS_le (k : ℕ) : S k ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.subset_span ⟨i.val, rfl⟩)
  have hS_mono {j k : ℕ} (hjk : j ≤ k) : S j ≤ S k :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
      Submodule.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hjk⟩, rfl⟩)
  have hW_le_of_mem {k : ℕ} (hk : (f ^ k) v ∈ S k) : W ≤ S k := by
    have hinv : ∀ x ∈ S k, f x ∈ S k := by
      intro x hx
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact (S k).add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact (S k).smul_mem c ha) hx
      obtain ⟨i, rfl⟩ := hy
      have hpow : f ((f ^ i.val) v) = (f ^ (i.val + 1)) v := by
        rw [pow_succ']; rfl
      rw [hpow]
      rcases Nat.lt_or_eq_of_le i.isLt with hlt | heq
      · exact Submodule.subset_span ⟨⟨i.val + 1, hlt⟩, rfl⟩
      · rw [Nat.succ_eq_add_one] at heq; rw [heq]; exact hk
    have hmem : ∀ n : ℕ, (f ^ n) v ∈ S k := by
      intro n
      induction n with
      | zero =>
        cases k with
        | zero => simpa using hk
        | succ k' => exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ k'⟩, rfl⟩
      | succ n ih =>
        rw [pow_succ']
        exact hinv _ ih
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  by_cases h : ∃ j < m, (f ^ j) v ∈ S j
  · obtain ⟨j, hjm, hj⟩ := h
    exact le_antisymm ((hW_le_of_mem hj).trans (hS_mono hjm.le)) (hS_le m)
  · push Not at h
    have hrank : ∀ k ≤ m, k ≤ Module.finrank K (S k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hkm : k < m := by omega
        have hlt : S k < S (k + 1) := lt_of_le_of_ne (hS_mono (Nat.le_succ k)) fun heq ↦
          h k hkm (heq ▸ Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        have ihk := ih (Nat.le_of_succ_le hk)
        omega
    exact (Submodule.eq_of_le_of_finrank_eq (hS_le m)
      (le_antisymm (Submodule.finrank_mono (hS_le m)) (hrank m le_rfl))).symm

/-- Krylov basis lemma: if a finite-dimensional `K`-vector space `Q` of dimension `e` is spanned
by `{T^i e₁, T^j e₂}`, then letting `r = finrank K (span {T^i e₁})` and `s = e - r`, the vectors
`{T^i e₁ | i < r} ∪ {T^j e₂ | j < s}` span `Q`. -/
theorem span_pow_finrank {K Q : Type u} [Field K] [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K Q] (T : Module.End K Q) (e₁ e₂ : Q) {e : ℕ}
    (hdim : Module.finrank K Q = e)
    (hgen : Submodule.span K (Set.range (fun n : ℕ ↦ (T ^ n) e₁) ∪
      Set.range (fun n : ℕ ↦ (T ^ n) e₂)) = ⊤) :
    ∃ r : Fin (e + 1),
      Submodule.span K (Set.range fun k : Fin e ↦
        if k.val < r.val then (T ^ k.val) e₁ else (T ^ (k.val - r.val)) e₂) = ⊤ := by
  let W₁ := Submodule.span K (Set.range fun n : ℕ ↦ (T ^ n) e₁)
  let r := Module.finrank K W₁
  have hr_le : r ≤ e := hdim ▸ Submodule.finrank_le W₁
  have hW₁_span : W₁ = Submodule.span K (Set.range fun i : Fin r ↦ (T ^ i.val) e₁) :=
    span_pow_finrank_single T e₁
  have hW₁_inv : ∀ x ∈ W₁, T x ∈ W₁ := by
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact W₁.add_mem ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact W₁.smul_mem c ha) hx
    obtain ⟨n, rfl⟩ := hy
    have hpow : T ((T ^ n) e₁) = (T ^ (n + 1)) e₁ := by rw [pow_succ']; rfl
    rw [hpow]
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  let Tbar : Module.End K (Q ⧸ W₁) := W₁.mapQ W₁ T fun x hx ↦ hW₁_inv x hx
  have hmkQ_pow (n : ℕ) (x : Q) : W₁.mkQ ((T ^ n) x) = (Tbar ^ n) (W₁.mkQ x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact congrArg Tbar ih
  have hdim_quot : Module.finrank K (Q ⧸ W₁) = e - r := by
    have hsum := W₁.finrank_quotient_add_finrank
    rw [hdim] at hsum
    change _ + r = e at hsum
    omega
  have hgen_quot : Submodule.span K (Set.range fun n : ℕ ↦ (Tbar ^ n) (W₁.mkQ e₂)) = ⊤ := by
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr W₁.mkQ_surjective, LinearMap.range_eq_map,
      ← hgen, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hmem : (T ^ n) e₁ ∈ W₁ := Submodule.subset_span ⟨n, rfl⟩
      have hzero : W₁.mkQ ((T ^ n) e₁) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [hzero]
      exact zero_mem _
    · rw [hmkQ_pow]
      exact Submodule.subset_span ⟨n, rfl⟩
  have hW₂_span := span_pow_finrank_single Tbar (W₁.mkQ e₂)
  dsimp only at hW₂_span
  rw [hgen_quot, finrank_top, hdim_quot] at hW₂_span
  have hmap_top :
      Submodule.map W₁.mkQ (Submodule.span K (Set.range fun j : Fin (e - r) ↦ (T ^ j.val) e₂)) =
        ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp_rw [Function.comp_def, hmkQ_pow]
    exact hW₂_span.symm
  rw [Submodule.map_mkQ_eq_top] at hmap_top
  refine ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, eq_top_iff.mpr ?_⟩
  rw [← hmap_top, sup_le_iff]
  refine ⟨?_, Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_)⟩
  · rw [hW₁_span]
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
    refine Submodule.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩, ?_⟩
    simp [i.isLt]
  · refine Submodule.subset_span ⟨⟨r + j.val, by omega⟩, ?_⟩
    simp [show ¬ (r + j.val < r) by omega]

private lemma span_range_pow_adjoinRoot {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    Submodule.span R (Set.range fun n : ℕ ↦ AdjoinRoot.root E ^ n) = ⊤ := by
  rw [eq_top_iff, ← (adjoinRootBasis hE hdeg).span_eq]
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
  refine Submodule.subset_span ⟨i.val, ?_⟩
  simp [adjoinRootBasis, AdjoinRoot.powerBasis'_gen]

private lemma algActionEnd_root_pow_fst {R : Type u} [CommRing R] (E : Polynomial R) (n : ℕ) :
    (algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E) ^ n) (1, 0) =
      (AdjoinRoot.root E ^ n, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E)
      ((algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E) ^ n) (1, 0)) = _
    rw [ih]
    ext <;> simp [algActionEnd, pow_succ']

private lemma algActionEnd_root_pow_snd {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) (n : ℕ) :
    (algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E) ^ n) (0, dualizingFormB hE hdeg 1) =
      (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E)
      ((algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E) ^ n) (0, dualizingFormB hE hdeg 1)) = _
    rw [ih]
    ext b
    · simp [algActionEnd]
    · simp [algActionEnd, dualizingFormB, pow_succ', mul_left_comm, mul_assoc]

private lemma tmul_linear_mem_span {R K P : Type u} [CommRing R] [Field K] [Algebra R K]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    [AddCommGroup P] [Module R P] (g : AdjoinRoot E →ₗ[R] P) (a : AdjoinRoot E) :
    (1 : K) ⊗ₜ[R] g a ∈
      Submodule.span K (Set.range fun n : ℕ ↦ (1 : K) ⊗ₜ[R] g (AdjoinRoot.root E ^ n)) := by
  have ha : a ∈ Submodule.span R (Set.range fun n : ℕ ↦ AdjoinRoot.root E ^ n) := by
    rw [span_range_pow_adjoinRoot hE hdeg]; trivial
  refine Submodule.span_induction (fun _ ⟨n, hn⟩ ↦ hn ▸ Submodule.subset_span ⟨n, rfl⟩)
    (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, tmul_add]; exact add_mem hx hy)
    (fun r _ _ hx ↦ by
      rw [map_smul, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K r]
      exact Submodule.smul_mem _ _ hx) ha

/-- Over any field `K` (`Algebra R K`), every `DPPoint` of `AdjoinRoot E` lies in the
`(r, e - r)`-chart for some `r : Fin (e + 1)`. -/
theorem exists_mem_dpChart_of_field {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    (N : DPPoint R (AdjoinRoot E) e K) :
    ∃ r : Fin (e + 1),
      N.1 ∈ Module.Grassmannian.chart K
        (fun i ↦ (1 : K) ⊗ₜ[R] dpChartVec hE hdeg r.val (e - r.val) (by omega) i) := by
  have : Module.Finite R (AdjoinRoot E) :=
    Module.Finite.of_basis (adjoinRootBasis hE hdeg)
  have : Module.Free R (AdjoinRoot E) :=
    Module.Free.of_basis (adjoinRootBasis hE hdeg)
  let M := K ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))
  let Q := M ⧸ N.1.toSubmodule
  have : FiniteDimensional K M := inferInstance
  have : FiniteDimensional K Q := inferInstance
  have hdim : Module.finrank K Q = e := N.1.finrank_quotient
  let t : Module.End K M := (algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E)).baseChange K
  have ht_inv : N.1.toSubmodule ∈ Module.End.invtSubmodule t :=
    ((dpPointIdeal_eq_bot_iff N.1).mp N.2).2 (AdjoinRoot.root E)
  let T : Module.End K Q :=
    N.1.toSubmodule.mapQ N.1.toSubmodule t ((Module.End.mem_invtSubmodule t).mp ht_inv)
  have hmkQ_pow (n : ℕ) (x : M) :
      N.1.toSubmodule.mkQ ((t ^ n) x) = (T ^ n) (N.1.toSubmodule.mkQ x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ']; exact congrArg T ih
  have ht_pow_tmul (n : ℕ) (z : AdjoinRoot E × Module.Dual R (AdjoinRoot E)) :
      (t ^ n) ((1 : K) ⊗ₜ[R] z) =
        (1 : K) ⊗ₜ[R] ((algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E) ^ n) z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change t ((t ^ n) ((1 : K) ⊗ₜ[R] z)) = _
      rw [ih]; dsimp only [t]; rw [LinearMap.baseChange_tmul]; rfl
  let e₁ : Q := N.1.toSubmodule.mkQ ((1 : K) ⊗ₜ[R] (1, 0))
  let e₂ : Q := N.1.toSubmodule.mkQ ((1 : K) ⊗ₜ[R] (0, dualizingFormB hE hdeg 1))
  have hT_e₁ (n : ℕ) :
      (T ^ n) e₁ = N.1.toSubmodule.mkQ ((1 : K) ⊗ₜ[R] (AdjoinRoot.root E ^ n, 0)) := by
    rw [← hmkQ_pow, ht_pow_tmul, algActionEnd_root_pow_fst]
  have hT_e₂ (n : ℕ) :
      (T ^ n) e₂ =
        N.1.toSubmodule.mkQ ((1 : K) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ n))) := by
    rw [← hmkQ_pow, ht_pow_tmul, algActionEnd_root_pow_snd hE hdeg]
  have hgenM : Submodule.span K
      (Set.range (fun n : ℕ ↦ (1 : K) ⊗ₜ[R] (AdjoinRoot.root E ^ n, (0 : Module.Dual R (AdjoinRoot E)))) ∪
       Set.range (fun n : ℕ ↦ (1 : K) ⊗ₜ[R] ((0 : AdjoinRoot E), dualizingFormB hE hdeg (AdjoinRoot.root E ^ n)))) =
      ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorProduct.inductionOn x (fun c z ↦ ?_) (fun a b ha hb ↦ add_mem ha hb)
    have hsmul : c ⊗ₜ[R] z = c • ((1 : K) ⊗ₜ[R] z) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul]
    refine Submodule.smul_mem _ c ?_
    have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
    rw [hz, tmul_add]
    refine add_mem ?_ ?_
    · refine Submodule.span_mono (Set.range_subset_iff.mpr fun n ↦ Or.inl ⟨n, rfl⟩)
        (tmul_linear_mem_span (K := K) hE hdeg
          (LinearMap.inl R (AdjoinRoot E) (Module.Dual R (AdjoinRoot E))) z.1)
    · obtain ⟨w, hw⟩ := (bijective_dualizingFormB hE hdeg).2 z.2
      rw [← hw]
      refine Submodule.span_mono (Set.range_subset_iff.mpr fun n ↦ Or.inr ⟨n, rfl⟩)
        (tmul_linear_mem_span (K := K) hE hdeg
          ((LinearMap.inr R (AdjoinRoot E) (Module.Dual R (AdjoinRoot E))).comp
            (dualizingFormB hE hdeg)) w)
  have hgenQ : Submodule.span K (Set.range (fun n : ℕ ↦ (T ^ n) e₁) ∪
      Set.range (fun n : ℕ ↦ (T ^ n) e₂)) = ⊤ := by
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _),
      LinearMap.range_eq_map, ← hgenM, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [← hT_e₁]; exact Submodule.subset_span (Or.inl ⟨n, rfl⟩)
    · rw [← hT_e₂]; exact Submodule.subset_span (Or.inr ⟨n, rfl⟩)
  obtain ⟨r, hr⟩ := span_pow_finrank T e₁ e₂ hdim hgenQ
  refine ⟨r, Module.Grassmannian.mem_chart_iff_sup_eq_top.mpr ?_⟩
  rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
  have heq : (fun k : Fin e ↦ N.1.toSubmodule.mkQ
        ((1 : K) ⊗ₜ[R] dpChartVec hE hdeg r.val (e - r.val) (by omega) k)) =
      (fun k : Fin e ↦ if k.val < r.val then (T ^ k.val) e₁ else (T ^ (k.val - r.val)) e₂) := by
    ext k
    dsimp only [dpChartVec]
    split_ifs with hk
    · rw [hT_e₁]
    · rw [hT_e₂]
  change Submodule.span K (Set.range (fun k : Fin e ↦ N.1.toSubmodule.mkQ
    ((1 : K) ⊗ₜ[R] dpChartVec hE hdeg r.val (e - r.val) (by omega) k))) = ⊤
  rw [heq]
  exact hr

/-- The `e + 1` charts `Spec (DPChartRing E r (e - r))` (`0 ≤ r ≤ e`) form an affine open cover of
`dpLocalModel R (AdjoinRoot E) e` over `Spec R`. -/
theorem exists_affineOpenCover_dpLocalModel_adjoinRoot {R : Type u} [CommRing R]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e) :
    ∃ U : Fin (e + 1) → (dpLocalModel R (AdjoinRoot E) e).Opens,
      (⨆ r : Fin (e + 1), U r) = ⊤ ∧
      ∀ r : Fin (e + 1),
        ∃ iso : Spec (.of (DPChartRing E r.val (e - r.val))) ≅ (U r).toScheme,
          iso.hom ≫ (U r).ι ≫ dpLocalModelToSpec R (AdjoinRoot E) e =
            Spec.map (CommRingCat.ofHom
              (algebraMap R (DPChartRing E r.val (e - r.val)))) := by
  dsimp only [dpLocalModel, dpLocalModelToSpec]
  let I := dpLocalModelIdeal R (AdjoinRoot E) e
  let x : Fin (e + 1) → Fin e → AdjoinRoot E × Module.Dual R (AdjoinRoot E) :=
    fun r ↦ dpChartVec hE hdeg r.val (e - r.val) (by omega)
  let U : Fin (e + 1) → I.subscheme.Opens :=
    fun r ↦ I.subschemeι ⁻¹ᵁ (Module.Grassmannian.chartι R (x r)).opensRange
  refine ⟨U, ?_, fun r ↦ ?_⟩
  · refine eq_top_iff.mpr fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    let X := I.subscheme
    let K := IsLocalRing.ResidueField (X.presheaf.stalk z)
    obtain ⟨φ, hφ⟩ := Spec.map_surjective
      (X.fromSpecResidueField z ≫ I.subschemeι ≫
        Module.Grassmannian.toSpec R (AdjoinRoot E × Module.Dual R (AdjoinRoot E)) e)
    let _ : Algebra R K := φ.hom.toAlgebra
    have hcomp : X.fromSpecResidueField z ≫ I.subschemeι ≫
          Module.Grassmannian.toSpec R (AdjoinRoot E × Module.Dual R (AdjoinRoot E)) e =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) := by rw [← hφ]; rfl
    let P : DPPoint R (AdjoinRoot E) e K :=
      (Module.Grassmannian.schemeIdealLocusHomEquiv
        (dpPointIdeal (R := R) (A := AdjoinRoot E) (g := e)) dpPointIdeal_map K).symm
        ⟨X.fromSpecResidueField z, hcomp⟩
    obtain ⟨r, hr⟩ := exists_mem_dpChart_of_field hE hdeg P
    have hz : I.subschemeι z ∈ (Module.Grassmannian.chartι R (x r)).opensRange := by
      let p : Spec (.of K) := (default : Spec (X.residueField z))
      have happ : Module.Grassmannian.toSchemeHom P.1 p = I.subschemeι z := by
        rw [Module.Grassmannian.toSchemeHom_schemeIdealLocusHomEquiv_symm_apply,
          Scheme.Hom.comp_apply]
        exact congrArg I.subschemeι (X.fromSpecResidueField_apply z p)
      rw [← happ]
      exact (Module.Grassmannian.toSchemeHom_apply_mem_opensRange_chartι_iff P.1 (x r) p).mpr hr
    exact ⟨r, hz⟩
  · obtain ⟨f, hf_surj, hf_ker⟩ :=
      exists_surj_algHom_chartAlgebra_dpChartRing hE hdeg r.val (e - r.val) (by omega)
    let R₁ := CommRingCat.of (Module.Grassmannian.ChartAlgebra R (x r))
    let S₁ := CommRingCat.of (DPChartRing E r.val (e - r.val))
    let g : Spec S₁ ⟶ Spec R₁ := Spec.map (CommRingCat.ofHom f.toRingHom)
    have : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ hf_surj
    have hker_g : g.ker = Scheme.IdealSheafData.ofIdealTop
        ((RingHom.ker f.toRingHom).map (Scheme.ΓSpecIso R₁).inv.hom) := by
      rw [Scheme.ker_of_isAffine]
      congr 1
      calc RingHom.ker g.appTop.hom
          _ = RingHom.ker (g.appTop ≫ (Scheme.ΓSpecIso S₁).hom).hom :=
            (RingHom.ker_comp_of_injective _
              (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S₁).hom).1).symm
          _ = (RingHom.ker f.toRingHom).comap (Scheme.ΓSpecIso R₁).hom.hom := by
            rw [Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
              RingHom.comap_ker]
          _ = (RingHom.ker f.toRingHom).map (Scheme.ΓSpecIso R₁).inv.hom :=
            Ideal.comap_symm (Scheme.ΓSpecIso R₁).symm.commRingCatIsoToRingEquiv
    have hker : I.comap (Module.Grassmannian.chartι R (x r)) = g.ker := by
      dsimp only [I, dpLocalModelIdeal]
      rw [Module.Grassmannian.comap_chartι_schemeIdealLocus, hker_g, hf_ker]
    let toSub : Spec S₁ ⟶ I.subscheme :=
      IsClosedImmersion.lift I.subschemeι (g ≫ Module.Grassmannian.chartι R (x r)) <| by
        rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
          Scheme.IdealSheafData.le_map_iff_comap_le, hker]
    have hfac : toSub ≫ I.subschemeι = g ≫ Module.Grassmannian.chartι R (x r) :=
      IsClosedImmersion.lift_fac _ _ _
    have hp1 : IsPullback g toSub (Module.Grassmannian.chartι R (x r)) I.subschemeι := by
      refine isPullback_of_isClosedImmersion _ _ _ _ hfac.symm ?_
      rw [Scheme.IdealSheafData.ker_subschemeι, hker]
    have hp2 : IsPullback
        (I.subschemeι ∣_ (Module.Grassmannian.chartι R (x r)).opensRange ≫
          (Module.Grassmannian.chartι R (x r)).isoOpensRange.inv)
        (U r).ι (Module.Grassmannian.chartι R (x r)) I.subschemeι :=
      (isPullback_morphismRestrict I.subschemeι
        (Module.Grassmannian.chartι R (x r)).opensRange).of_iso
        (Iso.refl _) (Module.Grassmannian.chartι R (x r)).isoOpensRange.symm
        (Iso.refl _) (Iso.refl _) (by simp) (by rfl) (by simp) (by simp)
    let iso : Spec S₁ ≅ (U r).toScheme := hp1.isoIsPullback _ _ hp2
    refine ⟨iso, ?_⟩
    rw [← Category.assoc, hp1.isoIsPullback_hom_snd _ _ hp2, ← Category.assoc, hfac,
      Category.assoc, Module.Grassmannian.chartι_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c ↦ f.commutes c)

end Lib.HilbertModularForms.Geometry.DelignePappas
