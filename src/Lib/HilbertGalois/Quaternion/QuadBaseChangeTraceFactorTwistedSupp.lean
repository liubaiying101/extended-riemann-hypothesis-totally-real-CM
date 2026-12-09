module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedLoc
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalTorus
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Local twisted double-coset support finiteness (split and non-split)

* `finite_splitTwistedZ_doubleCoset_support`: finiteness of the support of
  `q ↦ φ₁(q₁⁻¹ γ₁ q₂) * φ₂(q₂⁻¹ γ₂ q₁)` on `splitTwistedZ \ (GL₂(F_v) × GL₂(F_v)) / (K_v × K_v)`.
* `finite_nonSplitTwistedZ_doubleCoset_support`: finiteness of the support of
  `q ↦ φ(q⁻¹ γ σ_loc(q))` on `nonSplitTwistedZ \ GL₂(E_w) / K_w`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma mem_testFn_cover {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))} {φ : GL (Fin 2) (New.LocField v) → ℂ}
    (hφ : IsLocalTestFn U φ) {x : GL (Fin 2) (New.LocField v)} (hx : φ x ≠ 0) :
    x ∈ ⋃ r ∈ {r : GL (Fin 2) (New.LocField v) ⧸ U | φ r.out ≠ 0},
      (fun k : GL (Fin 2) (New.LocField v) ↦ r.out * k) '' (U : Set _) := by
  let r : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U x
  refine Set.mem_iUnion₂.mpr ⟨r, ?_, k.1⁻¹, U.inv_mem k.2, by dsimp only; rw [hk]; group⟩
  change φ r.out ≠ 0; rwa [hk, hφ.2.1 k.1 k.2]

section SplitTwistedSupport

variable (F : Type) [Field F] [NumberField F]

/-- Finiteness of the local twisted double-coset support at a split place. -/
theorem finite_splitTwistedZ_doubleCoset_support (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hKopen : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (hKcpt : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁ : IsLocalTestFn K_v φ₁) (hφ₂ : IsLocalTestFn K_v φ₂)
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (hreg : ((γ₁ * γ₂ : GL (Fin 2) (New.LocField v)) :
      Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * ((γ₁ * γ₂).det : New.LocField v))
    (hcomm_γ : γ₁ * γ₂ = γ₂ * γ₁) :
    Set.Finite {q : DoubleCoset.Quotient
        (splitTwistedZ F γ₁ γ₂ : Set (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)))
        (K_v.prod K_v : Set (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v))) |
      φ₁ (q.out.1⁻¹ * γ₁ * q.out.2) * φ₂ (q.out.2⁻¹ * γ₂ * q.out.1) ≠ 0} := by
  let G := GL (Fin 2) (New.LocField v); let δ := γ₁ * γ₂
  let Z_δ : Subgroup G := Subgroup.centralizer {δ}
  let Z_sp := splitTwistedZ F γ₁ γ₂; let K_sp := K_v.prod K_v
  let C₁ : Set G := ⋃ r ∈ {r : G ⧸ K_v | φ₁ r.out ≠ 0}, (fun k : G ↦ r.out * k) '' (K_v : Set G)
  let C₂ : Set G := ⋃ s ∈ {s : G ⧸ K_v | φ₂ s.out ≠ 0}, (fun k : G ↦ s.out * k) '' (K_v : Set G)
  let C : Set G := (fun p : G × G ↦ p.1 * p.2) '' (C₁ ×ˢ C₂)
  have hC : IsCompact C :=
    ((hφ₁.2.2.isCompact_biUnion fun _ _ ↦ hKcpt.image (continuous_const.mul continuous_id)).prod
      (hφ₂.2.2.isCompact_biUnion fun _ _ ↦ hKcpt.image (continuous_const.mul continuous_id))).image
        (continuous_fst.mul continuous_snd)
  let S_Q : Set (DoubleCoset.Quotient (Z_δ : Set G) (K_v : Set G)) := {p | p.out⁻¹ * δ * p.out ∈ C}
  have hS_Q : S_Q.Finite := QBCS.regular_doubleCoset_finite F v K_v hKopen δ hreg C hC
  have hγ₁_mem : γ₁ ∈ Z_δ := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; calc γ₁ * γ₂ * γ₁ = γ₁ * (γ₂ * γ₁) := by group
      _ = γ₁ * (γ₁ * γ₂) := by rw [← hcomm_γ]
  let f : DoubleCoset.Quotient (Z_δ : Set G) (K_v : Set G) × (G ⧸ K_v) →
      DoubleCoset.Quotient (Z_sp : Set (G × G)) (K_sp : Set (G × G)) :=
    fun ⟨q₁, r⟩ ↦ DoubleCoset.mk Z_sp K_sp (q₁.out, γ₁⁻¹ * q₁.out * r.out)
  refine ((hS_Q.prod hφ₁.2.2).image f).subset fun q hq ↦ ?_
  let q₁ : DoubleCoset.Quotient (Z_δ : Set G) (K_v : Set G) := DoubleCoset.mk Z_δ K_v q.out.1
  obtain ⟨z, hz, k₁, hk₁, hq₁_eq⟩ :=
    (DoubleCoset.eq (H := Z_δ) (K := K_v)).mp (DoubleCoset.out_eq' (H := Z_δ) (K := K_v) q₁).symm
  have hq₁_mem : q₁ ∈ S_Q := by
    refine ⟨(k₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2), q.out.2⁻¹ * γ₂ * q.out.1 * k₁),
      ⟨mem_testFn_cover hφ₁ (by rw [hφ₁.1 k₁⁻¹ (K_v.inv_mem hk₁)]; exact left_ne_zero_of_mul hq),
       mem_testFn_cover hφ₂ (by rw [hφ₂.2.1 k₁ hk₁]; exact right_ne_zero_of_mul hq)⟩, ?_⟩
    have hzδ : z⁻¹ * δ * z = δ := by
      rw [← Subgroup.mem_centralizer_iff.mp (Z_δ.inv_mem hz) δ rfl]; group
    dsimp only; rw [hq₁_eq]
    calc (k₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2)) * (q.out.2⁻¹ * γ₂ * q.out.1 * k₁)
        = k₁⁻¹ * q.out.1⁻¹ * δ * q.out.1 * k₁ := by simp only [δ]; group
      _ = k₁⁻¹ * q.out.1⁻¹ * (z⁻¹ * δ * z) * q.out.1 * k₁ := by rw [hzδ]
      _ = (z * q.out.1 * k₁)⁻¹ * δ * (z * q.out.1 * k₁) := by group
  let p₂ : G := γ₁⁻¹ * z * γ₁ * q.out.2
  have hzγ₁ : z * γ₁ = γ₁ * z := localCent_comm v hreg z hz γ₁ hγ₁_mem
  let r : G ⧸ K_v := QuotientGroup.mk (q₁.out⁻¹ * γ₁ * p₂)
  obtain ⟨k_r, hk_r⟩ := QuotientGroup.mk_out_eq_mul K_v (q₁.out⁻¹ * γ₁ * p₂)
  have hqp₂ : q₁.out⁻¹ * γ₁ * p₂ = k₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2) := by
    have hp₂_eq : p₂ = z * q.out.2 := by dsimp [p₂]; rw [mul_assoc γ₁⁻¹, hzγ₁]; group
    rw [hq₁_eq, hp₂_eq]
    calc (z * q.out.1 * k₁)⁻¹ * γ₁ * (z * q.out.2) = k₁⁻¹ * q.out.1⁻¹ * z⁻¹ * (γ₁ * z) * q.out.2 := by group
      _ = k₁⁻¹ * q.out.1⁻¹ * z⁻¹ * (z * γ₁) * q.out.2 := by rw [← hzγ₁]
      _ = k₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2) := by group
  have hr_mem : φ₁ r.out ≠ 0 := by
    rw [hk_r, hφ₁.2.1 k_r.1 k_r.2, hqp₂, hφ₁.1 k₁⁻¹ (K_v.inv_mem hk₁)]; exact left_ne_zero_of_mul hq
  refine ⟨(q₁, r), ⟨hq₁_mem, hr_mem⟩, ?_⟩
  change DoubleCoset.mk Z_sp K_sp (q₁.out, γ₁⁻¹ * q₁.out * r.out) = q
  have heq_pair : (q₁.out, γ₁⁻¹ * q₁.out * r.out) = (z, γ₁⁻¹ * z * γ₁) * q.out * (k₁, k_r.1) := by
    refine Prod.ext hq₁_eq ?_; simp only [Prod.snd_mul]; rw [hk_r]; dsimp only [p₂]; group
  rw [heq_pair]; conv_rhs => rw [← DoubleCoset.out_eq' (H := Z_sp) (K := K_sp) q]
  exact ((DoubleCoset.eq (H := Z_sp) (K := K_sp)).mpr
    ⟨(z, γ₁⁻¹ * z * γ₁), QBCS.splitOrb_iota_mem F γ₁ γ₂ hz, (k₁, k_r.1), ⟨hk₁, k_r.2⟩, rfl⟩).symm

end SplitTwistedSupport

section NonSplitTwistedSupport

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma continuous_locSigma_gl {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (New.locMap (quadExtGalAut F d).toRingHom hwσ)) := by
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hmat : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ g.1.map σ) := continuous_matrix fun i j ↦
    (New.continuous_locMap _ hwσ).comp ((continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ (g.1 : Fin 2 → Fin 2 → _)))))
  exact Units.continuous_iff.mpr ⟨hmat, by
    rw [show (fun g : GL (Fin 2) (New.LocField w) ↦ ((Matrix.GeneralLinearGroup.map σ g)⁻¹).1) =
      fun g ↦ (g⁻¹).1.map σ from funext fun g ↦ by rw [← map_inv]; rfl]
    exact hmat.comp continuous_inv⟩

private lemma exists_local_twisted_coboundary {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (inclδ : GL (Fin 2) (New.LocField w)) (Kconj : Subgroup (GL (Fin 2) (New.LocField w)))
    (hKconj : IsOpen (Kconj : Set (GL (Fin 2) (New.LocField w)))) :
    ∃ N₀ : ℕ, ∀ y ∈ Subgroup.centralizer ({inclδ} : Set (GL (Fin 2) (New.LocField w))),
      y * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) y = 1 →
      y ∈ localPrincipalCong w N₀ →
      ∃ u ∈ Subgroup.centralizer ({inclδ} : Set (GL (Fin 2) (New.LocField w))) ⊓ Kconj,
        u⁻¹ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) u = y := by
  let E := New.LocField w; let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let σ_loc := Matrix.GeneralLinearGroup.map (n := Fin 2) σ
  obtain ⟨m, hm1, hm_sub⟩ := exists_localPrincipalCong_subset_of_isOpen hKconj Kconj.one_mem
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero
  obtain ⟨k₂, hk₂⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr h2_ne)
  have hk₂_le : k₂.toAdd ≤ 0 := by
    have h2_le : Valued.v (2 : E) ≤ 1 := by
      rw [← one_add_one_eq_two]; exact (Valuation.map_add _ 1 1).trans (max_le (by simp) (by simp))
    rw [← hk₂] at h2_le; exact WithZero.exp_le_exp.mp h2_le
  let N₀ : ℕ := m + (-k₂.toAdd).toNat
  refine ⟨N₀, fun y hyZ hyσ hyN ↦ ?_⟩
  let u_mat : Matrix (Fin 2) (Fin 2) E := 1 + (2 : E)⁻¹ • (y.1 - 1)
  have hbd (i j : Fin 2) : Valued.v (u_mat i j - (1 : Matrix (Fin 2) (Fin 2) E) i j) ≤ WithZero.exp (-(m : ℤ)) := by
    have hsub : u_mat i j - (1 : Matrix (Fin 2) (Fin 2) E) i j =
        (2 : E)⁻¹ * (y.1 i j - (1 : Matrix (Fin 2) (Fin 2) E) i j) := by
      simp [u_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hpow : -(N₀ : ℤ) - k₂.toAdd = -(m : ℤ) := by
      dsimp only [N₀]; push_cast; rw [Int.toNat_of_nonneg (neg_nonneg.mpr hk₂_le)]; ring
    rw [hsub, map_mul, map_inv₀, ← hk₂]
    calc (WithZero.exp k₂.toAdd)⁻¹ * Valued.v (y.1 i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)
        ≤ (WithZero.exp k₂.toAdd)⁻¹ * WithZero.exp (-(N₀ : ℤ)) :=
          mul_le_mul_of_nonneg_left ((mem_localPrincipalCong_iff.mp hyN).2.2 i j) zero_le
      _ = WithZero.exp (-(m : ℤ)) := by rw [← WithZero.exp_neg, ← WithZero.exp_add, add_comm, ← sub_eq_add_neg, hpow]
  have hlt1 : WithZero.exp (-(m : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hint : ∀ i j : Fin 2, u_mat i j ∈ New.LocInt w := fun i j ↦ by
    rw [New.mem_LocInt]
    have h1_le : Valued.v ((1 : Matrix (Fin 2) (Fin 2) E) i j) ≤ 1 := by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    calc Valued.v (u_mat i j) = Valued.v ((u_mat i j - (1 : Matrix _ _ E) i j) + (1 : Matrix _ _ E) i j) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le ((hbd i j).trans hlt1.le) h1_le
  have hdiag (i : Fin 2) : Valued.v (u_mat i i) = 1 := by
    have hlt : Valued.v (1 - u_mat i i) < Valued.v (1 : E) := by
      rw [map_one, Valuation.map_sub_swap]; simpa using (hbd i i).trans_lt hlt1
    rw [show u_mat i i = 1 - (1 - u_mat i i) by ring, Valuation.map_sub_eq_of_lt_left _ hlt, map_one]
  have hoff (i j : Fin 2) (hne : i ≠ j) : Valued.v (u_mat i j) < 1 := by
    simpa [Matrix.one_apply_ne hne] using (hbd i j).trans_lt hlt1
  have hdet_v : Valued.v u_mat.det = 1 := by
    rw [Matrix.det_fin_two]
    have hlt : Valued.v (u_mat 0 1 * u_mat 1 0) < Valued.v (u_mat 0 0 * u_mat 1 1) := by
      rw [map_mul, map_mul, hdiag 0, hdiag 1, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hoff 1 0 one_ne_zero).le) (hoff 0 1 zero_ne_one)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_mul, hdiag 0, hdiag 1, one_mul]
  let u₀ : GL (Fin 2) E := QBCS.unitsMkMat u_mat (Valued.v.zero_iff.not.mp (by rw [hdet_v]; exact one_ne_zero))
  have hu₀_inv_int : ∀ i j : Fin 2, u₀⁻¹.1 i j ∈ New.LocInt w := fun i j ↦ by
    rw [New.mem_LocInt, show u₀⁻¹.1 i j = u_mat.det⁻¹ * u_mat.adjugate i j from rfl,
      map_mul, map_inv₀, hdet_v, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> exact (New.mem_LocInt).mp (hint _ _)
  have hu₀_Z : u₀ ∈ Subgroup.centralizer ({inclδ} : Set (GL (Fin 2) E)) := by
    rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
    have hy_comm : inclδ.1 * y.1 = y.1 * inclδ.1 := congrArg Units.val (Subgroup.mem_centralizer_iff.mp hyZ inclδ rfl)
    refine Units.ext ?_; change inclδ.1 * u_mat = u_mat * inclδ.1
    simp only [u_mat, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hy_comm]
  have hu₀_eq : u_mat = (2 : E)⁻¹ • (1 + y.1) := by
    have h22 : (2 : E)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2_ne
    refine Matrix.ext fun i j ↦ ?_; simp only [u_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc (1 : Matrix (Fin 2) (Fin 2) E) i j + (2 : E)⁻¹ * (y.1 i j - (1 : Matrix _ _ E) i j)
        = (2 : E)⁻¹ * 2 * (1 : Matrix _ _ E) i j + (2 : E)⁻¹ * (y.1 i j - (1 : Matrix _ _ E) i j) := by
            rw [h22, one_mul]
      _ = (2 : E)⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) E) i j + y.1 i j) := by ring
  have hσu₀ : σ_loc u₀ = u₀ * y⁻¹ := Units.ext <| Matrix.ext fun i j ↦ by
    have hσy_ent : σ (y.1 i j) = y⁻¹.1 i j := congrArg (fun M : GL (Fin 2) E ↦ M.1 i j) (eq_inv_of_mul_eq_one_right hyσ)
    have hσ2 : σ (2 : E)⁻¹ = (2 : E)⁻¹ := by rw [map_inv₀, map_ofNat]
    have hlhs : (σ_loc u₀).1 i j = (2 : E)⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) E) i j + y⁻¹.1 i j) := by
      change σ (u_mat i j) = _; rw [hu₀_eq]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add, hσ2, hσy_ent]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hrhs : (u₀ * y⁻¹).1 i j = (2 : E)⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) E) i j + y⁻¹.1 i j) := by
      change (u_mat * y⁻¹.1) i j = _; rw [hu₀_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
        show y.1 * y⁻¹.1 = (1 : Matrix (Fin 2) (Fin 2) E) from Units.mul_inv y, add_comm]; rfl
    exact hlhs.trans hrhs.symm
  have hu₀y_comm : u₀ * y = y * u₀ := Units.ext <| by
    change u_mat * y.1 = y.1 * u_mat
    rw [hu₀_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  refine ⟨u₀⁻¹, ⟨(Subgroup.centralizer {inclδ}).inv_mem hu₀_Z,
    Kconj.inv_mem (hm_sub (mem_localPrincipalCong_iff.mpr ⟨hint, hu₀_inv_int, hbd⟩))⟩, ?_⟩
  rw [inv_inv, map_inv, hσu₀, mul_inv_rev, inv_inv, ← mul_assoc, hu₀y_comm]; group

omit [Field F] [NumberField F] [Algebra F New.Ω] in
private lemma finite_nonSplitTwisted_fiber_abs {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (σ : G →* G) (hσ_cont : Continuous σ)
    (hσ_invol : ∀ g, σ (σ g) = g) (Z K Z_γ W : Subgroup G) (hZ_closed : IsClosed (Z : Set G))
    (hZ_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hσ_Z : ∀ {x}, x ∈ Z → σ x ∈ Z)
    (hZγ_mem : ∀ z ∈ Z, σ z = z → z ∈ Z_γ) (hK_cpt : IsCompact (K : Set G)) (hW_open : IsOpen (W : Set G))
    (γ : G) (hγ_Z : γ ∈ Z) (φ : G → ℂ) (hφ_left : ∀ u ∈ K, ∀ g, φ (u * g) = φ g)
    (C : Set G) (hC : IsCompact C) (hmem_C : ∀ x, φ x ≠ 0 → x ∈ C)
    (p : DoubleCoset.Quotient (Z : Set G) (K : Set G))
    (hW : ∀ y ∈ Z, y * σ y = 1 → y ∈ W → ∃ u ∈ Z ⊓ K.map (MulAut.conj p.out).toMonoidHom, u⁻¹ * σ u = y) :
    Set.Finite {q : DoubleCoset.Quotient (Z_γ : Set G) (K : Set G) |
      φ (q.out⁻¹ * γ * σ q.out) ≠ 0 ∧ DoubleCoset.mk Z K q.out = p} := by
  let ψ : G → G := fun x ↦ x⁻¹ * σ x
  have hψ_Z {x : G} (hx : x ∈ Z) : ψ x ∈ Z := Z.mul_mem (Z.inv_mem hx) (hσ_Z hx)
  have hψ_mul {a b : G} (ha : a ∈ Z) (hb : b ∈ Z) : ψ (a * b) = ψ a * ψ b := by
    have hcomm := hZ_comm (ψ a) (hψ_Z ha) b⁻¹ (Z.inv_mem hb)
    calc (a * b)⁻¹ * σ (a * b) = b⁻¹ * (a⁻¹ * σ a) * σ b := by rw [mul_inv_rev, map_mul]; group
      _ = ψ a * b⁻¹ * σ b := by rw [← hcomm]
      _ = ψ a * ψ b := by dsimp only [ψ]; group
  have hψ_inv {a : G} (ha : a ∈ Z) : ψ a⁻¹ = (ψ a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hψ_mul (Z.inv_mem ha) ha, inv_mul_cancel]; simp [ψ])
  have hψ_norm (x : G) : ψ x * σ (ψ x) = 1 := by dsimp only [ψ]; rw [map_mul, map_inv, hσ_invol]; group
  let C_p : Set G := (fun g : G ↦ p.out * g * (σ p.out)⁻¹ * γ⁻¹) ''
    ((fun t : G × G ↦ t.1 * σ t.2) '' (C ×ˢ (K : Set G)))
  have hC_p : IsCompact C_p := ((hC.prod hK_cpt).image (continuous_fst.mul
    (hσ_cont.comp continuous_snd))).image (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const)
  let D_G : Set G := C_p ∩ (Z : Set G) ∩ {y : G | y * σ y = 1}
  have hD_G : IsCompact D_G := hC_p.of_isClosed_subset
    ((hC_p.isClosed.inter hZ_closed).inter (isClosed_singleton.preimage (continuous_id.mul hσ_cont))) fun _ h ↦ h.1.1
  obtain ⟨s, -, hs_cov⟩ := hD_G.elim_nhds_subcover (fun d : G ↦ (fun y : G ↦ d⁻¹ * y) ⁻¹' (W : Set G))
    fun d _ ↦ (hW_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  let chooseX (d : G) : G := if h : ∃ x ∈ Z, d⁻¹ * ψ x ∈ W then h.choose else 1
  have hchooseX_Z (d : G) : chooseX d ∈ Z := by
    by_cases h : ∃ x ∈ Z, d⁻¹ * ψ x ∈ W <;> simp only [chooseX, h, ↓reduceDIte]
    · exact h.choose_spec.1
    · exact Z.one_mem
  refine ((s.image chooseX).image fun t ↦ DoubleCoset.mk Z_γ K (t * p.out)).finite_toSet.subset ?_
  rintro q ⟨hqφ, hqp⟩
  obtain ⟨x, hxZ, k, hk, hq_eq⟩ :=
    (DoubleCoset.eq (H := Z) (K := K)).mp ((DoubleCoset.out_eq' (H := Z) (K := K) p).trans hqp.symm)
  have hψx_mem : ψ x ∈ D_G := by
    refine ⟨⟨?_, hψ_Z hxZ⟩, hψ_norm x⟩
    have hxγ : x⁻¹ * γ * σ x = ψ x * γ := by
      have hcomm := hZ_comm γ hγ_Z (σ x) (hσ_Z hxZ)
      calc x⁻¹ * γ * σ x = x⁻¹ * (γ * σ x) := by group
        _ = x⁻¹ * (σ x * γ) := by rw [hcomm]
        _ = ψ x * γ := by dsimp only [ψ]; group
    have hku_eq : p.out⁻¹ * ψ x * γ * σ p.out = (k * (q.out⁻¹ * γ * σ q.out)) * σ k⁻¹ := by
      calc p.out⁻¹ * ψ x * γ * σ p.out = p.out⁻¹ * (ψ x * γ) * σ p.out := by group
        _ = p.out⁻¹ * (x⁻¹ * γ * σ x) * σ p.out := by rw [← hxγ]
        _ = k * (q.out⁻¹ * γ * σ q.out) * (σ k)⁻¹ := by rw [hq_eq]; simp only [map_mul]; group
        _ = (k * (q.out⁻¹ * γ * σ q.out)) * σ k⁻¹ := by rw [map_inv]
    refine ⟨p.out⁻¹ * ψ x * γ * σ p.out,
      ⟨(k * (q.out⁻¹ * γ * σ q.out), k⁻¹), ⟨hmem_C _ (by rwa [hφ_left k hk]), K.inv_mem hk⟩, hku_eq.symm⟩, ?_⟩
    dsimp only; group
  obtain ⟨d, hds, hd_mem⟩ := Set.mem_iUnion₂.mp (hs_cov hψx_mem)
  have hex_hit : ∃ z ∈ Z, d⁻¹ * ψ z ∈ W := ⟨x, hxZ, hd_mem⟩
  have hxd_mem : d⁻¹ * ψ (chooseX d) ∈ W := by simp only [chooseX, hex_hit, ↓reduceDIte]; exact hex_hit.choose_spec.2
  let t := chooseX d; have htZ : t ∈ Z := hchooseX_Z d
  let y := ψ (t⁻¹ * x)
  have hyW : y ∈ W := by
    rw [show y = (d⁻¹ * ψ t)⁻¹ * (d⁻¹ * ψ x) by
      rw [show y = ψ t⁻¹ * ψ x from hψ_mul (Z.inv_mem htZ) hxZ, hψ_inv htZ]; group]
    exact W.mul_mem (W.inv_mem hxd_mem) hd_mem
  obtain ⟨u, ⟨huZ, huK⟩, hu_eq⟩ := hW y (hψ_Z (Z.mul_mem (Z.inv_mem htZ) hxZ)) (hψ_norm _) hyW
  let z := x * u⁻¹ * t⁻¹
  have hzZ : z ∈ Z := Z.mul_mem (Z.mul_mem hxZ (Z.inv_mem huZ)) (Z.inv_mem htZ)
  have hψz : ψ z = 1 := by
    have huψ : ψ u = ψ t⁻¹ * ψ x := by dsimp only [ψ]; rw [hu_eq, ← hψ_mul (Z.inv_mem htZ) hxZ]
    rw [show ψ z = ψ x * ψ u⁻¹ * ψ t⁻¹ from by
        rw [hψ_mul (Z.mul_mem hxZ (Z.inv_mem huZ)) (Z.inv_mem htZ), hψ_mul hxZ (Z.inv_mem huZ)],
      hψ_inv huZ, huψ, hψ_inv htZ]; group
  have hz_mem : z ∈ Z_γ := hZγ_mem z hzZ (by calc σ z = z * ψ z := by dsimp only [ψ]; group
    _ = z := by rw [hψz, mul_one])
  obtain ⟨k_u, hk_u, hk_u_eq⟩ := huK
  have hu_p : u * p.out = p.out * k_u := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hk_u_eq; rw [← hk_u_eq]; group
  have hq_dc : q.out = z * (t * p.out) * (k_u * k) := by
    rw [hq_eq, show x = z * t * u by dsimp only [z]; group]
    calc (z * t * u) * p.out * k = z * t * (u * p.out) * k := by group
      _ = z * t * (p.out * k_u) * k := by rw [hu_p]
      _ = z * (t * p.out) * (k_u * k) := by group
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Finset.mem_image.mpr ⟨d, hds, rfl⟩, ?_⟩)
  conv_rhs => rw [← DoubleCoset.out_eq' (H := Z_γ) (K := K) q]
  rw [hq_dc]; exact (DoubleCoset.eq (H := Z_γ) (K := K)).mpr ⟨z, hz_mem, k_u * k, K.mul_mem hk_u hk, rfl⟩

/-- Finiteness of the local twisted double-coset support at a non-split place. -/
theorem finite_nonSplitTwistedZ_doubleCoset_support {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (K_w : Subgroup (GL (Fin 2) (New.LocField w)))
    (hKopen : IsOpen (K_w : Set (GL (Fin 2) (New.LocField w))))
    (hKcpt : IsCompact (K_w : Set (GL (Fin 2) (New.LocField w))))
    (φ : GL (Fin 2) (New.LocField w) → ℂ) (hφ : IsLocalTestFn K_w φ)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    Set.Finite {q : DoubleCoset.Quotient (nonSplitTwistedZ F hwσ γ : Set _) (K_w : Set _) |
      φ (q.out⁻¹ * γ * Matrix.GeneralLinearGroup.map
        (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out) ≠ 0} := by
  let G := GL (Fin 2) (New.LocField w)
  let σ_loc := Matrix.GeneralLinearGroup.map (n := Fin 2) (New.locMap (quadExtGalAut F d).toRingHom hwσ)
  let inclδ : G := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) δ
  let Z_w : Subgroup G := Subgroup.centralizer {inclδ}; let Z_γ := nonSplitTwistedZ F hwσ γ
  have hσ_cont : Continuous σ_loc := continuous_locSigma_gl F hwσ
  have hσ_invol (g : G) : σ_loc (σ_loc g) = g :=
    Units.ext (Matrix.ext fun i j ↦ QBCI.locSigma_involutive F hσ hwσ (g.1 i j))
  have hσ_incl : σ_loc inclδ = inclδ :=
    Units.ext (Matrix.ext fun i j ↦ QBCI.locSigma_comp_locIncl F hwσ (δ.1 i j))
  have hreg_w : inclδ.1.trace ^ 2 ≠ 4 * (inclδ.det : New.LocField w) := by
    intro heq; apply hreg; let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    apply ι.injective
    have htr : inclδ.1.trace = ι δ.1.trace := by simp [inclδ, ι, Matrix.trace, Fin.sum_univ_two]
    have hdet : (inclδ.det : New.LocField w) = ι (δ.det : New.LocField (w.below F)) := (RingHom.map_det ι δ.1).symm
    rw [map_pow, map_mul, map_ofNat, ← htr, ← hdet]; exact heq
  have hincl_norm : inclδ = γ * σ_loc γ := hnorm
  have hγ_Z : γ ∈ Z_w := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; calc inclδ * γ = (γ * σ_loc γ) * γ := by rw [hincl_norm]
      _ = γ * (σ_loc γ * γ) := by group
      _ = γ * σ_loc (γ * σ_loc γ) := by rw [map_mul, hσ_invol]
      _ = γ * inclδ := by rw [← hincl_norm, hσ_incl]
  have hZ_comm : ∀ a ∈ Z_w, ∀ b ∈ Z_w, a * b = b * a := localCent_comm w hreg_w
  have hZ_closed : IsClosed (Z_w : Set G) := by
    have heq : (Z_w : Set G) = {g : G | g * inclδ = inclδ * g} := by ext g; simp [Z_w, Subgroup.mem_centralizer_iff, eq_comm]
    rw [heq]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hσ_Z {x : G} (hx : x ∈ Z_w) : σ_loc x ∈ Z_w := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]
    have h1 := congrArg σ_loc (Subgroup.mem_centralizer_iff.mp hx inclδ rfl)
    rwa [map_mul, map_mul, hσ_incl] at h1
  let C : Set G := ⋃ r ∈ {r : G ⧸ K_w | φ r.out ≠ 0}, (fun k : G ↦ r.out * k) '' (K_w : Set G)
  have hC : IsCompact C := hφ.2.2.isCompact_biUnion fun _ _ ↦ hKcpt.image (continuous_const.mul continuous_id)
  let C'' : Set G := (fun t : G × G × G ↦ t.1 * σ_loc t.2.1 * t.2.2) '' (C ×ˢ C ×ˢ (K_w : Set G))
  have hC'' : IsCompact C'' := (hC.prod (hC.prod hKcpt)).image
    ((continuous_fst.mul (hσ_cont.comp (continuous_fst.comp continuous_snd))).mul (continuous_snd.comp continuous_snd))
  let S_P : Set (DoubleCoset.Quotient (Z_w : Set G) (K_w : Set G)) := {p | p.out⁻¹ * inclδ * p.out ∈ C''}
  have hS_P : S_P.Finite := QBCS.regular_doubleCoset_finite (quadExtField F d) w K_w hKopen inclδ hreg_w C'' hC''
  let supp : Set (DoubleCoset.Quotient (Z_γ : Set G) (K_w : Set G)) := {q | φ (q.out⁻¹ * γ * σ_loc q.out) ≠ 0}
  have hsupp_sub : supp ⊆ ⋃ p ∈ S_P, {q ∈ supp | DoubleCoset.mk Z_w K_w q.out = p} := by
    intro q hq
    let p : DoubleCoset.Quotient (Z_w : Set G) (K_w : Set G) := DoubleCoset.mk Z_w K_w q.out
    refine Set.mem_iUnion₂.mpr ⟨p, ?_, hq, rfl⟩
    obtain ⟨z, hz, k, hk, hp_eq⟩ :=
      (DoubleCoset.eq (H := Z_w) (K := K_w)).mp (DoubleCoset.out_eq' (H := Z_w) (K := K_w) p).symm
    have hzδ : z⁻¹ * inclδ * z = inclδ := by
      rw [← Subgroup.mem_centralizer_iff.mp (Z_w.inv_mem hz) inclδ rfl]; group
    let u := q.out⁻¹ * γ * σ_loc q.out
    have hσu : u * σ_loc u = q.out⁻¹ * inclδ * q.out := by simp only [u, map_mul, map_inv, hσ_invol, hincl_norm]; group
    refine ⟨(k⁻¹ * u, u, k), ⟨mem_testFn_cover hφ (by rwa [hφ.1 k⁻¹ (K_w.inv_mem hk)]), mem_testFn_cover hφ hq, hk⟩, ?_⟩
    dsimp only; rw [hp_eq]
    calc (k⁻¹ * u) * σ_loc u * k = k⁻¹ * (u * σ_loc u) * k := by group
      _ = k⁻¹ * (q.out⁻¹ * inclδ * q.out) * k := by rw [hσu]
      _ = k⁻¹ * q.out⁻¹ * (z⁻¹ * inclδ * z) * q.out * k := by rw [hzδ]; group
      _ = (z * q.out * k)⁻¹ * inclδ * (z * q.out * k) := by group
  refine (hS_P.biUnion fun p _ ↦ ?_).subset hsupp_sub
  let Kconj : Subgroup G := K_w.map (MulAut.conj p.out).toMonoidHom
  have hKconj_open : IsOpen (Kconj : Set G) := by
    have heq : (Kconj : Set G) = (fun y : G ↦ p.out⁻¹ * y * p.out) ⁻¹' (K_w : Set G) := by
      ext y; simp only [Kconj, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, h⟩ ↦ by rw [← h]; group; exact hk, fun hk ↦ ⟨p.out⁻¹ * y * p.out, hk, by group⟩⟩
    rw [heq]; exact hKopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨N₀, hN₀⟩ := exists_local_twisted_coboundary F hwσ inclδ Kconj hKconj_open
  exact finite_nonSplitTwisted_fiber_abs σ_loc hσ_cont hσ_invol Z_w K_w Z_γ (localPrincipalCong w N₀)
    hZ_closed hZ_comm hσ_Z (fun z hz hσz ↦ by change z * γ * (σ_loc z)⁻¹ = γ; rw [hσz, hZ_comm z hz γ hγ_Z]; group)
    hKcpt (isOpen_localPrincipalCong w N₀) γ hγ_Z φ hφ.1 C hC (fun _ hx ↦ mem_testFn_cover hφ hx) p hN₀

end NonSplitTwistedSupport

end Lib.HilbertGalois
