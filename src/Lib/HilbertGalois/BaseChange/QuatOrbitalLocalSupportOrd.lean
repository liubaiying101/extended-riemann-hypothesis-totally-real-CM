module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Lib.HilbertGalois.BaseChange.LocalWildNormTransfer
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux3
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Ordinary local orbital-sum support finiteness

Proves `localSupportAux_orbital_support_finite`: for regular `γ ∈ GL₂(F_u)` and open compact
`K ≤ GL₂(F_u)`, only finitely many double cosets in `locCentralizer γ \ GL₂(F_u) / (Z_u ⊔ K)`
have `x⁻¹ γ x ∈ Z_u · K g₀ K`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalSupportOrd

variable {F : Type} [Field F] [NumberField F]

private lemma continuous_gl_entry {u : New.FinPlace F} (i j : Fin 2) :
    Continuous (fun g : GL (Fin 2) (New.LocField u) ↦ g.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (show Continuous (fun g : GL (Fin 2) (New.LocField u) ↦ (g.val : Fin 2 → Fin 2 → New.LocField u))
      from Units.continuous_val))

private lemma trace_conj_gl {u : New.FinPlace F} (x γ : GL (Fin 2) (New.LocField u)) :
    (x⁻¹ * γ * x).val.trace = γ.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

private lemma det_conj_gl {u : New.FinPlace F} (x γ : GL (Fin 2) (New.LocField u)) :
    (x⁻¹ * γ * x).val.det = γ.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

private lemma val_ball_isCompact (u : New.FinPlace F) (N : ℕ) :
    IsCompact {x : New.LocField u | Valued.v x ≤ WithZero.exp (N : ℤ)} := by
  let π : New.LocField u := (New.uniformizer u).val
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := New.v_uniformizer u
  have hs : Valued.v (π⁻¹ ^ N) = WithZero.exp (N : ℤ) := by
    rw [map_pow, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; simp
  have heq : {x : New.LocField u | Valued.v x ≤ WithZero.exp (N : ℤ)} =
      (fun y : New.LocField u ↦ (π⁻¹ ^ N) * y) '' (New.LocInt u : Set (New.LocField u)) := by
    ext x; refine ⟨fun hx ↦ ⟨π ^ N * x, New.mem_LocInt.mpr ?_, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · rw [Valuation.map_mul, map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
      exact (mul_le_mul_of_nonneg_left hx zero_le).trans_eq (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    · dsimp only; rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (New.uniformizer u).ne_zero, one_pow, one_mul]
    · rw [← hyx]; exact show Valued.v (π⁻¹ ^ N * y) ≤ WithZero.exp (N : ℤ) from (Valuation.map_mul Valued.v (π⁻¹ ^ N) y).trans_le (by rw [hs]; exact mul_le_of_le_one_right' (New.mem_LocInt.mp hy))
  exact heq ▸ (New.isCompact_LocInt u).image (continuous_const.mul continuous_id)

private lemma compactBox_isCompact (u : New.FinPlace F) (N : ℕ) :
    IsCompact {g : GL (Fin 2) (New.LocField u) |
      (∀ i j : Fin 2, Valued.v (g.val i j) ≤ WithZero.exp (N : ℤ)) ∧
      (∀ i j : Fin 2, Valued.v ((g⁻¹).val i j) ≤ WithZero.exp (N : ℤ))} := by
  let M4 : Set (Matrix (Fin 2) (Fin 2) (New.LocField u)) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ {x | Valued.v x ≤ WithZero.exp (N : ℤ)}
  have hM4 : IsCompact M4 := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ val_ball_isCompact u N
  have hpre : {g : GL (Fin 2) (New.LocField u) |
      (∀ i j : Fin 2, Valued.v (g.val i j) ≤ WithZero.exp (N : ℤ)) ∧
      (∀ i j : Fin 2, Valued.v ((g⁻¹).val i j) ≤ WithZero.exp (N : ℤ))} =
      Units.embedProduct (α := Matrix (Fin 2) (Fin 2) (New.LocField u)) ⁻¹' (M4 ×ˢ (MulOpposite.op '' M4)) := by
    ext g; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i _ j _ ↦ h1 i j, (g⁻¹).val, fun i _ j _ ↦ h2 i j, rfl⟩,
      fun ⟨h1, _, h2, h2eq⟩ ↦ ⟨fun i j ↦ h1 i trivial j trivial, fun i j ↦ MulOpposite.op_inj.mp h2eq ▸ h2 i trivial j trivial⟩⟩
  exact hpre ▸ Units.isClosedEmbedding_embedProduct.isCompact_preimage (hM4.prod (hM4.image MulOpposite.continuous_op))

private lemma units_compactBox_isCompact (u : New.FinPlace F) (N : ℕ) :
    IsCompact {z : (New.LocField u)ˣ |
      Valued.v z.val ≤ WithZero.exp (N : ℤ) ∧ Valued.v (z⁻¹).val ≤ WithZero.exp (N : ℤ)} := by
  let B : Set (New.LocField u) := {x | Valued.v x ≤ WithZero.exp (N : ℤ)}
  have hB : IsCompact B := val_ball_isCompact u N
  have hpre : {z : (New.LocField u)ˣ |
      Valued.v z.val ≤ WithZero.exp (N : ℤ) ∧ Valued.v (z⁻¹).val ≤ WithZero.exp (N : ℤ)} =
      Units.embedProduct (α := New.LocField u) ⁻¹' (B ×ˢ (MulOpposite.op '' B)) := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (z⁻¹).val, h2, rfl⟩, fun ⟨h1, _, h2, h2eq⟩ ↦ ⟨h1, MulOpposite.op_inj.mp h2eq ▸ h2⟩⟩
  exact hpre ▸ Units.isClosedEmbedding_embedProduct.isCompact_preimage (hB.prod (hB.image MulOpposite.continuous_op))

private lemma isCompact_bound_v {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {u : New.FinPlace F} (f : X → New.LocField u) (hf : Continuous f) :
    ∃ N : ℕ, ∀ x ∈ s, Valued.v (f x) < WithZero.exp (N : ℤ) := by
  let U : ℕ → Set X := fun n ↦ f ⁻¹' {y : New.LocField u | Valued.v y < WithZero.exp (n : ℤ)}
  have hcov : s ⊆ ⋃ n : ℕ, U n := fun x _ ↦ by
    rcases eq_or_ne (Valued.v (f x)) 0 with h0 | hne
    · exact Set.mem_iUnion.mpr ⟨0, by simp [U, h0]⟩
    · set k := WithZero.log (Valued.v (f x))
      refine Set.mem_iUnion.mpr ⟨k.toNat + 1, ?_⟩
      change Valued.v (f x) < WithZero.exp ((k.toNat + 1 : ℕ) : ℤ)
      rw [← WithZero.exp_log hne, WithZero.exp_lt_exp]; change k < _; omega
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U (fun n ↦ (New.isOpen_v_lt u _).preimage hf) hcov
  refine ⟨t.sup id, fun x hx ↦ ?_⟩
  obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact hxn.trans_le (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Finset.le_sup (f := id) hn)))

private lemma continuous_scalar_gl2 (u : New.FinPlace F) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin 2) :
      (New.LocField u)ˣ → GL (Fin 2) (New.LocField u)) := by
  rw [Units.continuous_iff]
  have hmat : Continuous (fun x : New.LocField u ↦ Matrix.scalar (Fin 2) x) :=
    continuous_matrix fun i j ↦ by by_cases hij : i = j <;> simp [hij] <;> fun_prop
  exact ⟨hmat.comp Units.continuous_val, hmat.comp Units.continuous_coe_inv⟩

private lemma exists_compact_conj_of_support {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) {K : Subgroup (GL (Fin 2) (New.LocField u))}
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField u))))
    (g₀ : GL (Fin 2) (New.LocField u)) :
    ∃ C : Set (GL (Fin 2) (New.LocField u)), IsCompact C ∧
      ∀ x : GL (Fin 2) (New.LocField u),
        (∃ z : (New.LocField u)ˣ,
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * γ * x) ∈
            (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} *
              (K : Set (GL (Fin 2) (New.LocField u)))) →
        x⁻¹ * γ * x ∈ C := by
  let G := GL (Fin 2) (New.LocField u)
  let S₀ : Set G := (K : Set G) * {g₀} * (K : Set G)
  have hS₀ : IsCompact S₀ := (hK_comp.mul isCompact_singleton).mul hK_comp
  obtain ⟨N₁, hN₁⟩ := isCompact_bound_v hS₀ (fun g ↦ g.val.det) Units.continuous_val.matrix_det
  obtain ⟨N₂, hN₂⟩ := isCompact_bound_v hS₀ (fun g ↦ (g⁻¹).val.det) Units.continuous_coe_inv.matrix_det
  have hγ_ne : Valued.v γ.val.det ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr γ.det.ne_zero
  have hγi_ne : Valued.v (γ⁻¹).val.det ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr (γ⁻¹).det.ne_zero
  let N : ℕ := (WithZero.log (Valued.v γ.val.det) + N₂).toNat +
    (WithZero.log (Valued.v (γ⁻¹).val.det) + N₁).toNat + 1
  let Z_set : Set (New.LocField u)ˣ :=
    {z | Valued.v z.val ≤ WithZero.exp (N : ℤ) ∧ Valued.v (z⁻¹).val ≤ WithZero.exp (N : ℤ)}
  refine ⟨((Matrix.GeneralLinearGroup.scalar (Fin 2)) '' Z_set) * S₀,
    ((units_compactBox_isCompact u N).image (continuous_scalar_gl2 u)).mul hS₀, ?_⟩
  rintro x ⟨z, hz⟩
  let g := (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * γ * x)
  have hprod : x⁻¹ * γ * x = Matrix.GeneralLinearGroup.scalar (Fin 2) z * g := by dsimp [g]; group
  have hdet_z : z.val ^ 2 = γ.val.det * (g⁻¹).val.det := by
    have h2 : (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g).val.det = z.val ^ 2 * g.val.det := by
      rw [Units.val_mul, Matrix.det_mul, Matrix.det_fin_two]; simp [Matrix.GeneralLinearGroup.scalar, sq]
    have h3 : g.val.det * (g⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    calc z.val ^ 2 = (z.val ^ 2 * g.val.det) * (g⁻¹).val.det := by rw [mul_assoc, h3, mul_one]
      _ = γ.val.det * (g⁻¹).val.det := by rw [← h2, ← hprod, det_conj_gl]
  have hdet_zi : (z⁻¹).val ^ 2 = (γ⁻¹).val.det * g.val.det := by
    have h1 : ((x⁻¹ * γ * x)⁻¹).val.det = (γ⁻¹).val.det := by
      rw [show (x⁻¹ * γ * x)⁻¹ = x⁻¹ * γ⁻¹ * x by group, det_conj_gl]
    have h2 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) z * g)⁻¹).val.det =
        (z⁻¹).val ^ 2 * (g⁻¹).val.det := by
      rw [mul_inv_rev, ← map_inv, ← Matrix.GeneralLinearGroup.scalar_commute z⁻¹ g⁻¹, Units.val_mul,
        Matrix.det_mul, Matrix.det_fin_two]; simp [Matrix.GeneralLinearGroup.scalar, sq]
    have h3 : (g⁻¹).val.det * g.val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    calc (z⁻¹).val ^ 2 = ((z⁻¹).val ^ 2 * (g⁻¹).val.det) * g.val.det := by rw [mul_assoc, h3, mul_one]
      _ = (γ⁻¹).val.det * g.val.det := by rw [← h2, ← hprod, h1]
  have hsq_le : ∀ (a : New.LocField u) (b : WithZero (Multiplicative ℤ)),
      Valued.v a ^ 2 ≤ b ^ 2 → Valued.v a ≤ b := fun a b hab ↦ by
    by_contra! hlt; exact (pow_lt_pow_left₀ hlt zero_le two_ne_zero).not_ge hab
  have hz_mem : z ∈ Z_set := ⟨hsq_le z.val (WithZero.exp (N : ℤ)) <| by
    rw [← map_pow, hdet_z, Valuation.map_mul, ← WithZero.exp_log hγ_ne, ← WithZero.exp_nsmul]
    exact (mul_le_mul_of_nonneg_left (hN₂ g hz).le zero_le).trans <| by
      rw [← WithZero.exp_add, WithZero.exp_le_exp]
      change WithZero.log (Valued.v γ.val.det) + N₂ ≤ 2 • (N : ℤ); rw [nsmul_eq_mul]; simp [N]; omega,
    hsq_le (z⁻¹).val (WithZero.exp (N : ℤ)) <| by
    rw [← map_pow, hdet_zi, Valuation.map_mul, ← WithZero.exp_log hγi_ne, ← WithZero.exp_nsmul]
    exact (mul_le_mul_of_nonneg_left (hN₁ g hz).le zero_le).trans <| by
      rw [← WithZero.exp_add, WithZero.exp_le_exp]
      change WithZero.log (Valued.v (γ⁻¹).val.det) + N₁ ≤ 2 • (N : ℤ); rw [nsmul_eq_mul]; simp [N]; omega⟩
  exact hprod ▸ Set.mul_mem_mul (Set.mem_image_of_mem _ hz_mem) hz

private lemma finite_doubleCoset_of_compact_cover {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (C D : Set (GL (Fin 2) (New.LocField u))) (hD_comp : IsCompact D)
    (hcover : ∀ x : GL (Fin 2) (New.LocField u), x⁻¹ * γ * x ∈ C →
      ∃ t ∈ locCentralizer γ, t⁻¹ * x ∈ D) :
    let G := GL (Fin 2) (New.LocField u)
    {x : DoubleCoset.Quotient (locCentralizer γ : Set G) ((locCenter u ⊔ K : Subgroup G) : Set G) |
      x.out⁻¹ * γ * x.out ∈ C}.Finite := by
  let G := GL (Fin 2) (New.LocField u)
  let Y : Set G := Quotient.out '' ((QuotientGroup.mk : G → G ⧸ K) '' D)
  have hY_fin : Y.Finite := by
    have : DiscreteTopology (G ⧸ K) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro q
      refine QuotientGroup.induction_on q fun g ↦ ?_
      have hpre : (QuotientGroup.mk : G → G ⧸ K) ⁻¹' {(g : G ⧸ K)} =
          (fun x : G ↦ g⁻¹ * x) ⁻¹' (K : Set G) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
        exact ⟨fun h ↦ by simpa [mul_inv_rev] using K.inv_mem h,
          fun h ↦ by simpa [mul_inv_rev] using K.inv_mem h⟩
      have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' {(g : G ⧸ K)}) := by
        rw [hpre]
        exact hK_open.preimage (continuous_const.mul continuous_id)
      exact isOpen_coinduced.mpr hopen
    exact (hD_comp.image (QuotientGroup.continuous_mk (N := K))).finite_of_discrete.image Quotient.out
  refine (hY_fin.image (DoubleCoset.mk (locCentralizer γ) (locCenter u ⊔ K))).subset fun q hq ↦ ?_
  obtain ⟨t, ht, hd⟩ := hcover q.out hq
  let d := t⁻¹ * q.out
  have hk : (d : G ⧸ K).out⁻¹ * d ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' (d : G ⧸ K))
  refine ⟨(d : G ⧸ K).out, ⟨(d : G ⧸ K), ⟨d, hd, rfl⟩, rfl⟩, ?_⟩
  rw [← Quotient.out_eq' q]
  exact (DoubleCoset.eq.mpr ⟨t⁻¹, (locCentralizer γ).inv_mem ht,
    ((d : G ⧸ K).out⁻¹ * d)⁻¹, (locCenter u ⊔ K).inv_mem (Subgroup.mem_sup_right hk),
    by simp only [d]; group⟩).symm

private def upperMat {u : New.FinPlace F} (y : New.LocField u) : GL (Fin 2) (New.LocField u) :=
  ⟨!![1, y; 0, 1], !![1, -y; 0, 1],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma continuous_upperMat (u : New.FinPlace F) : Continuous (upperMat (u := u)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [upperMat] <;> fun_prop,
    continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [upperMat] <;> fun_prop⟩

private def compMat {u : New.FinPlace F} (m : GL (Fin 2) (New.LocField u)) (hm : m.val 1 0 ≠ 0) :
    GL (Fin 2) (New.LocField u) :=
  ⟨!![1, m.val 0 0; 0, m.val 1 0], !![1, -(m.val 0 0) * (m.val 1 0)⁻¹; 0, (m.val 1 0)⁻¹],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hm],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hm]⟩

private lemma compMat_conj {u : New.FinPlace F} (m : GL (Fin 2) (New.LocField u)) (hm : m.val 1 0 ≠ 0) :
    ((compMat m hm)⁻¹ * m * compMat m hm).val = !![0, -m.val.det; 1, m.val.trace] := by
  have hmul : m.val * (compMat m hm).val = (compMat m hm).val * !![0, -m.val.det; 1, m.val.trace] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [compMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  calc ((compMat m hm)⁻¹ * m * compMat m hm).val
      = (((compMat m hm)⁻¹).val * (compMat m hm).val) * !![0, -m.val.det; 1, m.val.trace] := by
        simp [mul_assoc, Units.val_mul, hmul]
    _ = !![0, -m.val.det; 1, m.val.trace] := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

private lemma split_orbital_support_finite {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField u))) (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (C : Set (GL (Fin 2) (New.LocField u))) (hC_comp : IsCompact C)
    (hsplit : ∃ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det = 0) :
    let G := GL (Fin 2) (New.LocField u)
    {x : DoubleCoset.Quotient (locCentralizer γ : Set G) ((locCenter u ⊔ K : Subgroup G) : Set G) |
      x.out⁻¹ * γ * x.out ∈ C}.Finite := by
  obtain ⟨μ₁, hμ₁⟩ := hsplit; let μ₂ := γ.val.trace - μ₁
  have htr : μ₁ + μ₂ = γ.val.trace := by dsimp [μ₂]; ring
  have hdet : μ₁ * μ₂ = γ.val.det := by dsimp [μ₂]; linear_combination -hμ₁
  have hdet_ne : γ.val.det ≠ 0 := by simpa using γ.det.ne_zero
  let a := Units.mk0 μ₁ (fun h ↦ hdet_ne (by rw [← hdet, h, zero_mul]))
  let b := Units.mk0 μ₂ (fun h ↦ hdet_ne (by rw [← hdet, h, mul_zero]))
  have hab : a ≠ b := fun h ↦ hreg <| by have h1 : μ₁ = μ₂ := congrArg Units.val h; rw [← htr, ← hdet, h1]; ring
  obtain ⟨h₀, hh₀⟩ := exists_conj_diagGL_fin_two γ a b hab htr hdet
  let γ' := TauCeti.diagGL ![a, b]; let G := GL (Fin 2) (New.LocField u)
  let C' : Set G := (locMaxCompact u : Set G) * C * (locMaxCompact u : Set G)
  have hK₀ := heckeOpsAux_isOpen_isCompact_locMaxCompact u
  obtain ⟨N₀, hN₀⟩ := isCompact_bound_v ((hK₀.2.mul hC_comp).mul hK₀.2) (fun g ↦ g.val 0 1) (continuous_gl_entry 0 1)
  have hv_ab_ne : Valued.v (a.val - b.val) ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr (sub_ne_zero.mpr (Units.val_injective.ne hab))
  let M₁ : ℕ := (N₀ - WithZero.log (Valued.v (a.val - b.val))).toNat
  let D_split : Set G := (fun y ↦ h₀ * y) '' ((upperMat '' {y : New.LocField u | Valued.v y ≤ WithZero.exp (M₁ : ℤ)}) * (locMaxCompact u : Set G))
  have hD_split : IsCompact D_split := (((val_ball_isCompact u M₁).image (continuous_upperMat u)).mul hK₀.2).image (continuous_const.mul continuous_id)
  refine finite_doubleCoset_of_compact_cover γ K hK_open C D_split hD_split fun x hx ↦ ?_
  let x' := h₀⁻¹ * x
  have hx' : x'⁻¹ * γ' * x' ∈ C := by rwa [show x'⁻¹ * γ' * x' = x⁻¹ * γ * x by simp only [x', γ', ← hh₀]; group]
  obtain ⟨t₁, t₂, b₀, u_mat, k₀, hu_mat, hk₀, hx'_eq⟩ := gl2_iwasawa_right x'
  let t' := TauCeti.diagGL ![t₁, t₂]
  have ht' : t' ∈ locCentralizer γ' := (mem_locCentralizer_diagGL_iff hab).mpr ⟨by simp [t'], by simp [t']⟩
  have hu_conj : u_mat⁻¹ * γ' * u_mat ∈ C' := by
    have ht'_eq : t'⁻¹ * γ' * t' = γ' := ht'
    have h1 : x'⁻¹ * γ' * x' = k₀⁻¹ * (u_mat⁻¹ * γ' * u_mat) * k₀ := by
      rw [hx'_eq]; calc (t' * u_mat * k₀)⁻¹ * γ' * (t' * u_mat * k₀) = k₀⁻¹ * (u_mat⁻¹ * (t'⁻¹ * γ' * t') * u_mat) * k₀ := by group
        _ = _ := by rw [ht'_eq]
    rw [show u_mat⁻¹ * γ' * u_mat = k₀ * (x'⁻¹ * γ' * x') * k₀⁻¹ by rw [h1]; group]
    exact Set.mul_mem_mul (Set.mul_mem_mul hk₀ hx') ((locMaxCompact u).inv_mem hk₀)
  have hu_inv : (u_mat⁻¹).val = !![1, -b₀; 0, 1] := by
    have hprod : !![1, -b₀; 0, 1] * u_mat.val = 1 := Matrix.ext fun i j ↦ by
      rw [hu_mat]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc (u_mat⁻¹).val = (!![1, -b₀; 0, 1] * u_mat.val) * (u_mat⁻¹).val := by rw [hprod, Matrix.one_mul]
      _ = !![1, -b₀; 0, 1] := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have h01 : (u_mat⁻¹ * γ' * u_mat).val 0 1 = (a.val - b.val) * b₀ := by
    have hγ'_val : γ'.val = !![a.val, 0; 0, b.val] := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [γ']
    rw [Units.val_mul, Units.val_mul, hu_inv, hu_mat, hγ'_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hb₀_val : Valued.v b₀ ≤ WithZero.exp (M₁ : ℤ) := by
    rcases eq_or_ne (Valued.v b₀) 0 with h0 | hb₀_ne
    · simp [h0]
    · have hlt := hN₀ (u_mat⁻¹ * γ' * u_mat) hu_conj
      rw [h01, Valuation.map_mul, ← WithZero.exp_log hv_ab_ne, ← WithZero.exp_log hb₀_ne, ← WithZero.exp_add, WithZero.exp_lt_exp] at hlt
      rw [← WithZero.exp_log hb₀_ne, WithZero.exp_le_exp]; omega
  let t := h₀ * t' * h₀⁻¹
  refine ⟨t, ?_, u_mat * k₀, Set.mul_mem_mul ⟨b₀, hb₀_val, Units.ext (by rw [hu_mat]; rfl)⟩ hk₀, ?_⟩
  · change t⁻¹ * γ * t = γ
    have ht'_eq : t'⁻¹ * γ' * t' = γ' := ht'
    calc t⁻¹ * γ * t = h₀ * (t'⁻¹ * (h₀⁻¹ * γ * h₀) * t') * h₀⁻¹ := by simp only [t]; group
      _ = h₀ * γ' * h₀⁻¹ := by rw [hh₀, ht'_eq]
      _ = γ := by rw [show γ' = h₀⁻¹ * γ * h₀ from hh₀.symm]; group
  · rw [show x = h₀ * x' by simp [x'], hx'_eq]; simp only [t, t']; group

private lemma elliptic_orbital_support_finite {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u))
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (C : Set (GL (Fin 2) (New.LocField u))) (hC_comp : IsCompact C) :
    let G := GL (Fin 2) (New.LocField u)
    {x : DoubleCoset.Quotient (locCentralizer γ : Set G) ((locCenter u ⊔ K : Subgroup G) : Set G) |
      x.out⁻¹ * γ * x.out ∈ C}.Finite := by
  let G := GL (Fin 2) (New.LocField u)
  let C_conj : Set G := C ∩ {g : G | g.val.trace = γ.val.trace ∧ g.val.det = γ.val.det}
  have hC_conj_comp : IsCompact C_conj :=
    hC_comp.inter_right ((isClosed_eq Units.continuous_val.matrix_trace continuous_const).inter
      (isClosed_eq Units.continuous_val.matrix_det continuous_const))
  by_cases hC_ne : C_conj.Nonempty
  · have hγ10 : γ.val 1 0 ≠ 0 := fun h0 ↦ hellip (γ.val 0 0) <| by
      simp [Matrix.trace_fin_two, Matrix.det_fin_two, h0]; ring
    let f_poly : New.LocField u → ℝ := fun y ↦ ‖y ^ 2 - γ.val.trace * y + γ.val.det‖
    obtain ⟨y₀, _, hy₀_min⟩ := (hC_conj_comp.image (continuous_gl_entry 0 0)).exists_isMinOn
      (hC_ne.image _) (continuous_norm.comp
        (((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).add continuous_const)).continuousOn
    have hv_y₀_ne : Valued.v (y₀ ^ 2 - γ.val.trace * y₀ + γ.val.det) ≠ 0 :=
      (Valuation.ne_zero_iff Valued.v).mpr (hellip y₀)
    obtain ⟨N00, hN00⟩ := isCompact_bound_v hC_comp (fun g ↦ g.val 0 0) (continuous_gl_entry 0 0)
    obtain ⟨N01, hN01⟩ := isCompact_bound_v hC_comp (fun g ↦ g.val 0 1) (continuous_gl_entry 0 1)
    obtain ⟨N10, hN10⟩ := isCompact_bound_v hC_comp (fun g ↦ g.val 1 0) (continuous_gl_entry 1 0)
    let N_C : ℕ := max N00 (max N01 N10); let M₀ : ℕ := (N_C - WithZero.log (Valued.v (y₀ ^ 2 - γ.val.trace * y₀ + γ.val.det))).toNat; let N_ell : ℕ := N_C + M₀
    let D_ell : Set G := (fun y ↦ compMat γ hγ10 * y) ''
      {g : G | (∀ i j : Fin 2, Valued.v (g.val i j) ≤ WithZero.exp (N_ell : ℤ)) ∧ (∀ i j : Fin 2, Valued.v ((g⁻¹).val i j) ≤ WithZero.exp (N_ell : ℤ))}
    refine finite_doubleCoset_of_compact_cover γ K hK_open C D_ell ((compactBox_isCompact u N_ell).image (continuous_const.mul continuous_id)) fun x hx ↦ ?_
    let g := x⁻¹ * γ * x
    have hg_min : Valued.v (y₀ ^ 2 - γ.val.trace * y₀ + γ.val.det) ≤ Valued.v (g.val 0 0 ^ 2 - γ.val.trace * g.val 0 0 + γ.val.det) := by
      have hnorm : f_poly y₀ ≤ f_poly (g.val 0 0) := hy₀_min ⟨g, ⟨hx, trace_conj_gl x γ, det_conj_gl x γ⟩, rfl⟩
      have hq_gt : (1 : NNReal) < u.q := by exact_mod_cast u.one_lt_q
      simp only [f_poly, NumberField.FinitePlace.norm_def, NNReal.coe_le_coe] at hnorm
      exact (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le.mp hnorm
    have hpoly_eq : g.val 0 0 ^ 2 - γ.val.trace * g.val 0 0 + γ.val.det = -(g.val 0 1 * g.val 1 0) := by
      rw [← trace_conj_gl x γ, ← det_conj_gl x γ, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
    have hv_g10_lb : WithZero.exp (-(M₀ : ℤ)) ≤ Valued.v (g.val 1 0) := by
      rw [hpoly_eq, Valuation.map_neg, Valuation.map_mul, ← WithZero.exp_log hv_y₀_ne] at hg_min
      have hg01_ne : Valued.v (g.val 0 1) ≠ 0 := fun h0 ↦ by simp [h0] at hg_min
      have hg10_ne : Valued.v (g.val 1 0) ≠ 0 := fun h0 ↦ by simp [h0] at hg_min
      have hg01_lt : Valued.v (g.val 0 1) < WithZero.exp (N_C : ℤ) :=
        (hN01 g hx).trans_le (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))))
      rw [← WithZero.exp_log hg01_ne, ← WithZero.exp_log hg10_ne, ← WithZero.exp_add, WithZero.exp_le_exp] at hg_min
      rw [← WithZero.exp_log hg01_ne, WithZero.exp_lt_exp] at hg01_lt; rw [← WithZero.exp_log hg10_ne, WithZero.exp_le_exp]; omega
    have hg10_ne : g.val 1 0 ≠ 0 := fun h0 ↦ by have := hv_g10_lb; simp [h0] at this
    have hg00_le : Valued.v (g.val 0 0) ≤ WithZero.exp (N_C : ℤ) := (hN00 g hx).le.trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (le_max_left _ _)))
    have hg10_le : Valued.v (g.val 1 0) ≤ WithZero.exp (N_C : ℤ) := (hN10 g hx).le.trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hg10_inv_le : Valued.v (g.val 1 0)⁻¹ ≤ WithZero.exp (M₀ : ℤ) := by
      rw [map_inv₀]; exact inv_le_of_inv_le₀ (by simp) ((WithZero.exp_neg (M₀ : ℤ)).symm ▸ hv_g10_lb)
    have h1_le : Valued.v (1 : New.LocField u) ≤ WithZero.exp (N_ell : ℤ) := by
      rw [map_one, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
    let t := x * compMat g hg10_ne * (compMat γ hγ10)⁻¹
    refine ⟨t, ?_, (compMat g hg10_ne)⁻¹, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, by simp only [t]; group⟩
    · change t⁻¹ * γ * t = γ
      have hcg : (compMat g hg10_ne)⁻¹ * g * compMat g hg10_ne = (compMat γ hγ10)⁻¹ * γ * compMat γ hγ10 := Units.ext <| by
        rw [compMat_conj g hg10_ne, compMat_conj γ hγ10, trace_conj_gl x γ, det_conj_gl x γ]
      calc t⁻¹ * γ * t = compMat γ hγ10 * ((compMat g hg10_ne)⁻¹ * g * compMat g hg10_ne) * (compMat γ hγ10)⁻¹ := by simp only [t, g]; group
        _ = γ := by rw [hcg]; group
    · have hinv : ((compMat g hg10_ne)⁻¹).val = !![1, -(g.val 0 0) * (g.val 1 0)⁻¹; 0, (g.val 1 0)⁻¹] := rfl
      rw [hinv]; fin_cases i <;> fin_cases j <;> dsimp
      · exact h1_le
      · rw [Valuation.map_mul, Valuation.map_neg]; exact (mul_le_mul' hg00_le hg10_inv_le).trans_eq (by rw [← WithZero.exp_add]; rfl)
      · simp
      · exact hg10_inv_le.trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Nat.le_add_left _ _)))
    · rw [inv_inv]; have hval : (compMat g hg10_ne).val = !![1, g.val 0 0; 0, g.val 1 0] := rfl
      rw [hval]; fin_cases i <;> fin_cases j <;> dsimp
      · exact h1_le
      · exact hg00_le.trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Nat.le_add_right _ _)))
      · simp
      · exact hg10_le.trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Nat.le_add_right _ _)))
  · refine Set.Subsingleton.finite fun q₁ hq₁ _ _ ↦ ?_
    exact absurd ⟨q₁.out⁻¹ * γ * q₁.out, hq₁, trace_conj_gl q₁.out γ, det_conj_gl q₁.out γ⟩ hC_ne

/-- For regular `γ ∈ GL₂(F_u)` and open compact `K ≤ GL₂(F_u)`, the support of the ordinary local
orbital sum in `locCentralizer γ \ GL₂(F_u) / (Z_u ⊔ K)` is finite. -/
theorem localSupportAux_orbital_support_finite {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField u))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField u))))
    (g₀ : GL (Fin 2) (New.LocField u)) :
    let G := GL (Fin 2) (New.LocField u)
    {x : DoubleCoset.Quotient (locCentralizer γ : Set G)
        ((locCenter u ⊔ K : Subgroup G) : Set G) |
      ∃ z : (New.LocField u)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * γ * x.out) ∈
          (K : Set G) * {g₀} * (K : Set G)}.Finite := by
  obtain ⟨C, hC_comp, hC_sub⟩ := exists_compact_conj_of_support γ hK_comp g₀
  have hfin : {x : DoubleCoset.Quotient (locCentralizer γ : Set (GL (Fin 2) (New.LocField u)))
      ((locCenter u ⊔ K : Subgroup _) : Set _) | x.out⁻¹ * γ * x.out ∈ C}.Finite := by
    by_cases hsplit : ∃ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det = 0
    · exact split_orbital_support_finite γ hreg K hK_open C hC_comp hsplit
    · push Not at hsplit
      exact elliptic_orbital_support_finite γ hsplit K hK_open C hC_comp
  exact hfin.subset fun x hx ↦ hC_sub x.out hx

end LocalSupportOrd
end Lib.HilbertGalois.BaseChange
