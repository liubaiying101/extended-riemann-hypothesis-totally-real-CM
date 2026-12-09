module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.QuatWeightRep
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Definite Petersson positivity and Hecke adjointness

Re-exports `finite_cosetStab_quot` and `quatWeightInner_weightRep` (via `DefiniteStab` and
`QuatWeightRep`) and proves:
* `definitePetersson_self_pos`: positive definiteness of `definitePetersson`.
* `definitePetersson_quatHeckeOp_adjoint`: adjointness of `quatHeckeOp g K` for `2 ≤ k`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField ComplexConjugate

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma quatWeightDiag_pos (D : QuatAlg F) (w : QuatWeight F)
    (idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) : 0 < quatWeightDiag D w idx :=
  Finset.prod_pos fun τ _ ↦ mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (idx τ).isLt))))
    (pow_pos (abs_pos.mpr ((map_ne_zero _).mpr D.hb)) _)

private lemma quatWeightInner_self_eq (D : QuatAlg F) (w : QuatWeight F) (u : QuatWeightSpace F w) :
    quatWeightInner D w u u =
      ((∑ idx, quatWeightDiag D w idx * Complex.normSq (u idx) : ℝ) : ℂ) := by
  simp only [quatWeightInner, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [mul_assoc, mul_comm (conj (u idx)) (u idx), Complex.mul_conj]

private lemma stabProjCard_pos (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic) : 0 < D.stabProjCard K g := by
  have := finite_cosetStab_quot D hdef K hopen hcpt g; exact Nat.card_pos

/-- Positive definiteness of the Petersson inner product on `DefiniteQuatForms`. -/
theorem definitePetersson_self_pos (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hne : f ≠ 0) :
    0 < (definitePetersson D k K f f).re := by
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen; let _ : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  let term (q : QuatDoubleCoset D K) : ℝ :=
    ((D.stabProjCard K q.out : ℝ)⁻¹ * (finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2)) *
      ∑ idx, quatWeightDiag D (QuatWeight.parallel k) idx * Complex.normSq (f q.out idx)
  have hre : (definitePetersson D k K f f).re = ∑ q : QuatDoubleCoset D K, term q := by
    simp only [definitePetersson, tsum_fintype, quatWeightInner_self_eq, term]; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnn (q : QuatDoubleCoset D K) : 0 ≤ term q :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (zpow_nonneg (finIdeleNorm_pos _).le _))
      (Finset.sum_nonneg fun idx _ ↦ mul_nonneg (quatWeightDiag_pos D _ idx).le (Complex.normSq_nonneg _))
  obtain ⟨g, hg⟩ : ∃ g, f g ≠ 0 := Function.ne_iff.mp hne
  let q₀ : QuatDoubleCoset D K := Quotient.mk (quatDoubleCosetSetoid D K) g
  obtain ⟨γ, u, hgu⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) g
  have hfq₀ : f q₀.out ≠ 0 := fun h0 ↦ hg <| by rw [hgu, hf.2.2 u u.2, hf.2.1 γ q₀.out, h0]; exact map_zero _
  obtain ⟨idx₀, hidx₀⟩ : ∃ idx, f q₀.out idx ≠ 0 := Function.ne_iff.mp hfq₀
  have hq₀_pos : 0 < term q₀ := mul_pos
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (stabProjCard_pos D hdef K hopen hcpt q₀.out))) (zpow_pos (finIdeleNorm_pos _) _))
    (lt_of_lt_of_le (mul_pos (quatWeightDiag_pos D _ idx₀) (Complex.normSq_pos.mpr hidx₀))
      (Finset.single_le_sum (fun idx _ ↦ mul_nonneg (quatWeightDiag_pos D _ idx).le (Complex.normSq_nonneg _)) (Finset.mem_univ idx₀)))
  rw [hre]; exact lt_of_lt_of_le hq₀_pos (Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ q₀))

private lemma prod_realEmb_nrd_mul_finIdeleNorm (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (γ : D.Carrierˣ) :
    ((finIdeleNorm (D.adelicNrd (D.diagEmb γ)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) *
      (∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ ((k : ℤ) - 2)) = 1 := by
  have hpos : ∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.val) := fun τ ↦
    (NumberField.isTotallyPositive_iff.mp (D.isTotallyPositive_nrd_of_definite hdef γ)) τ (IsTotallyReal.isReal τ)
  have hnrd0 : D.nrd γ.val ≠ 0 := fun h0 ↦ by
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := hpos τ₀; rw [h0, map_zero] at this; exact lt_irrefl 0 this
  have hprod : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.val) = (Algebra.norm ℚ (D.nrd γ.val) : ℝ) := by
    have h : ((∏ w : InfinitePlace F, realEmb w (D.nrd γ.val) : ℝ) : ℂ) = ((Algebra.norm ℚ (D.nrd γ.val) : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (D.nrd γ.val)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (D.nrd γ.val))
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ (D.nrd γ.val)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
        ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        (fun w ↦ w.embedding (D.nrd γ.val)) (fun φ ↦ φ (D.nrd γ.val)) fun _ ↦ rfl
    exact_mod_cast h
  have hadelic : D.adelicNrd (D.diagEmb γ) = New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0) :=
    Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
  have hpf := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.val) hnrd0)
  simp only [Units.val_mk0] at hpf
  rw [abs_of_pos (hprod ▸ Finset.prod_pos fun τ _ ↦ hpos τ), ← hadelic] at hpf
  have hpow : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by omega
  rw [hpow]; simp_rw [zpow_natCast]
  have hprod_pow : (∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ (k - 2)) =
      ((Algebra.norm ℚ (D.nrd γ.val) : ℝ) ^ (k - 2) : ℂ) := by
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_prod, Finset.prod_pow, hprod]
  rw [hprod_pow, Complex.ofReal_pow, ← mul_pow, ← Complex.ofReal_mul, hpf, Complex.ofReal_one, one_pow]

private def peterssonPair (D : QuatAlg F) (k : ℕ)
    (f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)) (x y : D.QuatAdelic) : ℂ :=
  ((finIdeleNorm (D.adelicNrd x)) ^ ((k : ℤ) - 2) : ℂ) *
    quatWeightInner D (QuatWeight.parallel k) (f₁ x) (f₂ y)

private lemma peterssonPair_mul_left {D : QuatAlg F} {k : ℕ} {K : Subgroup D.QuatAdelic}
    (hcpt : IsCompact (K : Set D.QuatAdelic)) {f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf₁ : f₁ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) {u : D.QuatAdelic} (hu : u ∈ K) (x y : D.QuatAdelic) :
    peterssonPair D k f₁ f₂ (x * u) y = peterssonPair D k f₁ f₂ x y := by
  simp only [peterssonPair, map_mul, finIdeleNorm_mul, finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt hu, mul_one, hf₁.2.2 u hu x]

private lemma peterssonPair_mul_right {D : QuatAlg F} {k : ℕ} {K : Subgroup D.QuatAdelic}
    {f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)} (hf₂ : f₂ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K)
    {u : D.QuatAdelic} (hu : u ∈ K) (x y : D.QuatAdelic) :
    peterssonPair D k f₁ f₂ x (y * u) = peterssonPair D k f₁ f₂ x y := by simp only [peterssonPair, hf₂.2.2 u hu y]

private lemma peterssonPair_diagEmb (D : QuatAlg F) (hdef : D.IsDefiniteQuat) {k : ℕ} (hk : 2 ≤ k)
    (K : Subgroup D.QuatAdelic) {f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf₁ : f₁ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K)
    (hf₂ : f₂ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (γ : D.Carrierˣ) (x y : D.QuatAdelic) :
    peterssonPair D k f₁ f₂ (D.diagEmb γ * x) (D.diagEmb γ * y) = peterssonPair D k f₁ f₂ x y := by
  simp only [peterssonPair, map_mul, finIdeleNorm_mul, hf₁.2.1 γ x, hf₂.2.1 γ y]
  rw [quatWeightInner_weightRep D hdef (QuatWeight.parallel k) (fun _ ↦ hk) γ (f₁ x) (f₂ y)]
  have hpow : ∀ τ : InfinitePlace F, ((QuatWeight.parallel k).k τ : ℤ) - 2 + 2 * (QuatWeight.parallel k).detPow τ = (k : ℤ) - 2 :=
    fun _ ↦ by simp [QuatWeight.parallel]
  simp_rw [hpow]
  rw [Complex.ofReal_mul, mul_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
    mul_assoc, mul_left_comm ((finIdeleNorm (D.adelicNrd x) ^ ((k : ℤ) - 2) : ℝ) : ℂ),
    ← mul_assoc ((finIdeleNorm (D.adelicNrd (D.diagEmb γ)) ^ ((k : ℤ) - 2) : ℝ) : ℂ),
    prod_realEmb_nrd_mul_finIdeleNorm D hdef hk γ, one_mul]

omit [IsTotallyReal F] in
private lemma diagEmb_centerUnitsIn (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {z : D.Carrierˣ} (hz : z ∈ D.centerUnitsIn K) :
    D.diagEmb z ∈ K ∧ ∀ a : D.QuatAdelic, a * D.diagEmb z = D.diagEmb z * a := by
  refine ⟨hz.2, fun a ↦ Units.ext ?_⟩
  obtain ⟨c, hc⟩ := hz.1
  have hval : (D.diagEmb z : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) c.val) := by
    rw [← hc]; ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
  change (a : D.AdelicRing) * (D.diagEmb z : D.AdelicRing) = (D.diagEmb z : D.AdelicRing) * a
  rw [hval, Algebra.commutes]

omit [IsTotallyReal F] in
private lemma mem_cosetStab_iff' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (γ : D.Carrierˣ) : γ ∈ D.cosetStab K g ↔ g⁻¹ * D.diagEmb γ * g ∈ K := by
  change D.diagEmb γ ∈ K.map (MulAut.conj g).toMonoidHom ↔ _
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [show g⁻¹ * D.diagEmb γ * g = u by rw [← h]; group], fun h ↦ ⟨_, h, by group⟩⟩

private def DoubleCosetLift (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (q q' : QuatDoubleCoset D K) : Type _ :=
  { x : D.Carrierˣ ⧸ D.centerUnitsIn K //
    q.out⁻¹ * D.diagEmb x.out * q'.out ∈ doubleCoset g (K : Set D.QuatAdelic) K }

open scoped Pointwise in
omit [IsTotallyReal F] in
private lemma doubleCosetFiberExists (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (q q' : QuatDoubleCoset D K) :
    ∃ e : { v : DecompQuotient K K g // Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' } ×
        (D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)) ≃ DoubleCosetLift D K g q q',
      ∀ v h', ∃ k : K, D.diagEmb (e (v, h')).1.out * q'.out = q.out * (v.1.out : D.QuatAdelic) * g * (k : D.QuatAdelic) := by
  classical
  let V := { v : DecompQuotient K K g // Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' }
  let H' := D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)
  have hex (v : V) : ∃ (γ : D.Carrierˣ) (u : K), q.out * (v.1.out : D.QuatAdelic) * g = D.diagEmb γ * q'.out * (u : D.QuatAdelic) :=
    Quotient.exact ((Quotient.out_eq q').trans v.2.symm)
  let γv (v : V) := (hex v).choose; let uv (v : V) := (hex v).choose_spec.choose
  have hγv (v : V) : q.out * (v.1.out : D.QuatAdelic) * g = D.diagEmb (γv v) * q'.out * (uv v : D.QuatAdelic) :=
    (hex v).choose_spec.choose_spec
  have hprod (v : V) (h' : H') : ∃ (z : D.centerUnitsIn K) (k : K),
      (QuotientGroup.mk (s := D.centerUnitsIn K) (γv v * h'.out.1)).out = γv v * h'.out.1 * z.1 ∧
      q.out⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K) (γv v * h'.out.1)).out * q'.out =
        (v.1.out : D.QuatAdelic) * g * (k : D.QuatAdelic) := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K) (γv v * h'.out.1)
    have hzK := diagEmb_centerUnitsIn D K z.2
    have hh'K : q'.out⁻¹ * D.diagEmb h'.out.1 * q'.out ∈ K := (mem_cosetStab_iff' D K q'.out h'.out.1).mp h'.out.2
    refine ⟨z, ⟨_, K.mul_mem (K.mul_mem (K.inv_mem (uv v).2) hh'K) hzK.1⟩, hz, ?_⟩
    rw [hz]; simp only [map_mul]
    have h1 : q.out⁻¹ * D.diagEmb (γv v) * q'.out = (v.1.out : D.QuatAdelic) * g * (uv v : D.QuatAdelic)⁻¹ := by
      simpa [mul_assoc] using (congrArg (fun t ↦ q.out⁻¹ * t * (uv v : D.QuatAdelic)⁻¹) (hγv v)).symm
    calc q.out⁻¹ * (D.diagEmb (γv v) * D.diagEmb h'.out.1 * D.diagEmb z.1) * q'.out
        = (q.out⁻¹ * D.diagEmb (γv v) * q'.out) * (q'.out⁻¹ * D.diagEmb h'.out.1 * q'.out) * D.diagEmb z.1 := by
          rw [mul_assoc q.out⁻¹ _ q'.out, mul_assoc (D.diagEmb (γv v) * D.diagEmb h'.out.1) _ q'.out, ← hzK.2 q'.out]; group
      _ = _ := by rw [h1]; group
  let toFun : V × H' → DoubleCosetLift D K g q q' := fun ⟨v, h'⟩ ↦
    ⟨QuotientGroup.mk (γv v * h'.out.1), by
      obtain ⟨_, k, _, hk⟩ := hprod v h'; rw [hk]; exact mem_doubleCoset.mpr ⟨v.1.out, v.1.out.2, k, k.2, by group⟩⟩
  let hdecomp (x : DoubleCosetLift D K g q q') := mem_doubleCoset.mp x.2
  let k₁ (x : DoubleCosetLift D K g q q') := (hdecomp x).choose; let k₂ (x : DoubleCosetLift D K g q q') := (hdecomp x).choose_spec.2.choose
  let v0 (x : DoubleCosetLift D K g q q') : DecompQuotient K K g := QuotientGroup.mk ⟨k₁ x, (hdecomp x).choose_spec.1⟩
  let n_el (x : DoubleCosetLift D K g q q') : K :=
    let m := (QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁ x, (hdecomp x).choose_spec.1⟩).choose
    ⟨(k₂ x)⁻¹ * (g⁻¹ * (m : D.QuatAdelic) * g), K.mul_mem (K.inv_mem (hdecomp x).choose_spec.2.choose_spec.1) (conj_mem_of_stabilizer g m)⟩
  have hqeq (x : DoubleCosetLift D K g q q') :
      q.out * ((v0 x).out : D.QuatAdelic) * g = D.diagEmb x.1.out * q'.out * (n_el x : D.QuatAdelic) := by
    have hm := (QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁ x, (hdecomp x).choose_spec.1⟩).choose_spec
    have hvn : ((v0 x).out : D.QuatAdelic) = k₁ x * ((QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁ x, (hdecomp x).choose_spec.1⟩).choose : D.QuatAdelic) := by
      simpa [v0, Subgroup.coe_mul] using congrArg Subtype.val hm
    have hdec : q.out⁻¹ * D.diagEmb x.1.out * q'.out = k₁ x * g * k₂ x := (hdecomp x).choose_spec.2.choose_spec.2
    calc q.out * ((v0 x).out : D.QuatAdelic) * g = q.out * (k₁ x * g * k₂ x) * (n_el x : D.QuatAdelic) := by rw [hvn]; dsimp [n_el]; group
      _ = _ := by rw [← hdec]; group
  have hv_rel (x : DoubleCosetLift D K g q q') : Quotient.mk (quatDoubleCosetSetoid D K) (q.out * ((v0 x).out : D.QuatAdelic) * g) = q' := by
    rw [← Quotient.out_eq q', eq_comm]; exact Quotient.sound ⟨x.1.out, n_el x, hqeq x⟩
  let invV (x : DoubleCosetLift D K g q q') : V := ⟨v0 x, hv_rel x⟩
  have hstab (x : DoubleCosetLift D K g q q') : (γv (invV x))⁻¹ * x.1.out ∈ D.cosetStab K q'.out := by
    rw [mem_cosetStab_iff']
    have h1 := congrArg (fun t ↦ q'.out⁻¹ * (D.diagEmb (γv (invV x)))⁻¹ * t * (n_el x : D.QuatAdelic)⁻¹) ((hγv (invV x)).symm.trans (hqeq x))
    rw [show q'.out⁻¹ * D.diagEmb ((γv (invV x))⁻¹ * x.1.out) * q'.out = (uv (invV x) : D.QuatAdelic) * (n_el x : D.QuatAdelic)⁻¹ from by
      simpa [map_mul, map_inv, mul_assoc] using h1.symm]
    exact K.mul_mem (uv (invV x)).2 (K.inv_mem (n_el x).2)
  let invFun : DoubleCosetLift D K g q q' → V × H' := fun x ↦ (invV x, QuotientGroup.mk ⟨(γv (invV x))⁻¹ * x.1.out, hstab x⟩)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun v h' ↦ ?_⟩
  · rintro ⟨v, h'⟩; set x := toFun (v, h')
    obtain ⟨z, k, hz, hk⟩ := hprod v h'
    have hv_eq : v0 x = v.1 := by
      rw [← QuotientGroup.out_eq' v.1]; dsimp [v0]; rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((k₁ x)⁻¹ * (v.1.out : D.QuatAdelic)) ∈ ConjAct.toConjAct g • K
      have hrel : (k₁ x)⁻¹ * (v.1.out : D.QuatAdelic) = g * ((k₂ x) * (k : D.QuatAdelic)⁻¹) * g⁻¹ := by
        calc (k₁ x)⁻¹ * (v.1.out : D.QuatAdelic) = (k₁ x)⁻¹ * ((v.1.out : D.QuatAdelic) * g * k) * k⁻¹ * g⁻¹ := by simp; group
          _ = (k₁ x)⁻¹ * (k₁ x * g * k₂ x) * k⁻¹ * g⁻¹ := by rw [← hk, (hdecomp x).choose_spec.2.choose_spec.2]
          _ = _ := by simp; group
      rw [hrel]; exact ⟨_, K.mul_mem (hdecomp x).choose_spec.2.choose_spec.1 (K.inv_mem k.2), rfl⟩
    have hv_sub : invV x = v := Subtype.ext hv_eq
    have hmk : ∀ (v₁ : V) (hv₁ : v₁ = v) hst, (QuotientGroup.mk ⟨(γv v₁)⁻¹ * x.1.out, hst⟩ : H') = h' := by
      rintro v₁ rfl _; rw [← QuotientGroup.out_eq' h', QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((γv v₁)⁻¹ * x.1.out)⁻¹ * h'.out.1 ∈ D.centerUnitsIn K
      rw [show ((γv v₁)⁻¹ * x.1.out)⁻¹ * h'.out.1 = z.1⁻¹ by change ((γv v₁)⁻¹ * (QuotientGroup.mk _).out)⁻¹ * _ = _; rw [hz]; group]
      exact (D.centerUnitsIn K).inv_mem z.2
    exact Prod.ext hv_sub (hmk _ hv_sub _)
  · intro x; apply Subtype.ext; dsimp [toFun, invFun]
    let h' : H' := QuotientGroup.mk ⟨(γv (invV x))⁻¹ * x.1.out, hstab x⟩
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul ((D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)) ⟨(γv (invV x))⁻¹ * x.1.out, hstab x⟩
    have hz' : h'.out.1 = (γv (invV x))⁻¹ * x.1.out * z.1 := by simpa [h', Subgroup.coe_mul] using congrArg Subtype.val hz
    change QuotientGroup.mk (γv (invV x) * h'.out.1) = x.1
    rw [show γv (invV x) * h'.out.1 = x.1.out * z.1 by rw [hz', ← mul_assoc, mul_inv_cancel_left], ← QuotientGroup.out_eq' x.1, QuotientGroup.eq]
    simpa [show (x.1.out * z.1)⁻¹ * x.1.out = ((z.1 : D.Carrierˣ))⁻¹ by group] using (D.centerUnitsIn K).inv_mem z.2
  · obtain ⟨_, k, _, hk⟩ := hprod v h'; refine ⟨k, ?_⟩
    change D.diagEmb (toFun (v, h')).1.out * q'.out = _
    rw [← show q.out * (q.out⁻¹ * D.diagEmb (toFun (v, h')).1.out * q'.out) = D.diagEmb (toFun (v, h')).1.out * q'.out by group, hk]; group

omit [IsTotallyReal F] in
private lemma out_inv_eq_inv_out_mul (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (y : D.Carrierˣ ⧸ D.centerUnitsIn K) :
    ∃ z : D.centerUnitsIn K, (y⁻¹).out = y.out⁻¹ * z.1 := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K) y.out⁻¹
  have hmk : (QuotientGroup.mk (s := D.centerUnitsIn K) y.out⁻¹ : D.Carrierˣ ⧸ D.centerUnitsIn K) = y⁻¹ := by
    change (QuotientGroup.mk y.out)⁻¹ = y⁻¹; rw [QuotientGroup.out_eq']
  exact ⟨z, by rw [← hmk]; exact hz⟩

omit [IsTotallyReal F] in
private lemma doubleCosetLiftInv_exists (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (q q' : QuatDoubleCoset D K) :
    ∃ e : DoubleCosetLift D K g q q' ≃ DoubleCosetLift D K g⁻¹ q' q, ∀ x, (e x).1 = x.1⁻¹ := by
  have hmem {g' : D.QuatAdelic} {q₁ q₂ : QuatDoubleCoset D K} (x : DoubleCosetLift D K g' q₁ q₂) :
      q₂.out⁻¹ * D.diagEmb (x.1⁻¹).out * q₁.out ∈ doubleCoset g'⁻¹ (K : Set D.QuatAdelic) K := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ := mem_doubleCoset.mp x.2
    obtain ⟨z, hout⟩ := out_inv_eq_inv_out_mul D K x.1
    have hzK := diagEmb_centerUnitsIn D K z.2
    have hk'' : q₂.out⁻¹ * (D.diagEmb x.1.out)⁻¹ * q₁.out = k₂⁻¹ * g'⁻¹ * k₁⁻¹ := by simpa [mul_assoc, mul_inv_rev] using congrArg Inv.inv hk
    have hinv_eq : q₂.out⁻¹ * D.diagEmb (x.1⁻¹).out * q₁.out = k₂⁻¹ * g'⁻¹ * (k₁⁻¹ * D.diagEmb z.1) := by
      rw [hout, map_mul, map_inv, mul_assoc q₂.out⁻¹, mul_assoc (D.diagEmb x.1.out)⁻¹ _ q₁.out, ← hzK.2 q₁.out,
        ← mul_assoc (D.diagEmb x.1.out)⁻¹ q₁.out, ← mul_assoc q₂.out⁻¹ _ (D.diagEmb z.1),
        ← mul_assoc q₂.out⁻¹ (D.diagEmb x.1.out)⁻¹ q₁.out, hk'']; group
    rw [hinv_eq]; exact mem_doubleCoset.mpr ⟨k₂⁻¹, K.inv_mem hk₂, k₁⁻¹ * D.diagEmb z.1, K.mul_mem (K.inv_mem hk₁) hzK.1, rfl⟩
  exact ⟨⟨fun x ↦ ⟨x.1⁻¹, hmem x⟩, fun y ↦ ⟨y.1⁻¹, by simpa only [inv_inv] using hmem y⟩,
    fun x ↦ Subtype.ext (inv_inv x.1), fun y ↦ Subtype.ext (inv_inv y.1)⟩, fun _ ↦ rfl⟩

private lemma definitePetersson_left_expand (D : QuatAlg F) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    [Fintype (QuatDoubleCoset D K)] [Fintype (DecompQuotient K K g)]
    (f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)) :
    definitePetersson D k K (quatHeckeOp g K f₁) f₂ =
      ((finIdeleNorm (D.adelicNrd g)) ^ (2 - (k : ℤ)) : ℂ) *
        ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
          ∑ v : DecompQuotient K K g, peterssonPair D k f₁ f₂ (q.out * (v.out : D.QuatAdelic) * g) q.out := by
  simp only [definitePetersson, tsum_fintype, quatHeckeOp, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [quatWeightInner]; simp_rw [Finset.sum_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hnrd : ((finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2) : ℂ) =
      ((finIdeleNorm (D.adelicNrd g)) ^ (2 - (k : ℤ)) : ℂ) *
        ((finIdeleNorm (D.adelicNrd (q.out * (v.out : D.QuatAdelic) * g))) ^ ((k : ℤ) - 2) : ℂ) := by
    rw [map_mul, map_mul, finIdeleNorm_mul, finIdeleNorm_mul,
      finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt v.out.2, mul_one, Complex.ofReal_mul, mul_zpow]
    have hpos : (finIdeleNorm (D.adelicNrd g) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (finIdeleNorm_pos _).ne'
    rw [show (2 : ℤ) - k = -((k : ℤ) - 2) by ring, zpow_neg,
      mul_left_comm ((finIdeleNorm (D.adelicNrd g) : ℂ) ^ ((k : ℤ) - 2))⁻¹, inv_mul_cancel₀ (zpow_ne_zero _ hpos), mul_one]
  simp only [peterssonPair, quatWeightInner, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]
  rw [hnrd]; exact Finset.sum_congr rfl fun idx _ ↦ by rw [← mul_assoc q.out]; ring

private lemma definitePetersson_right_expand (D : QuatAlg F) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    [Fintype (QuatDoubleCoset D K)] [Fintype (DecompQuotient K K g⁻¹)]
    (f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)) :
    definitePetersson D k K f₁ (quatHeckeOp g⁻¹ K f₂) =
      ∑ q' : QuatDoubleCoset D K, (D.stabProjCard K q'.out : ℂ)⁻¹ *
        ∑ w : DecompQuotient K K g⁻¹, peterssonPair D k f₁ f₂ q'.out (q'.out * (w.out : D.QuatAdelic) * g⁻¹) := by
  simp only [definitePetersson, tsum_fintype, quatHeckeOp, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  simp only [quatWeightInner]; simp_rw [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [peterssonPair, quatWeightInner, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [← mul_assoc q'.out]; ring

private lemma sum_prod_fst {A B : Type*} [Fintype A] [Fintype B] (φ : A → ℂ) :
    (∑ p : A × B, φ p.1) = (Nat.card B : ℂ) * ∑ a : A, φ a := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, ← Finset.mul_sum]

private lemma definitePetersson_fiber_eq (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    {f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf₁ : f₁ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K)
    (hf₂ : f₂ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K)
    (q q' : QuatDoubleCoset D K)
    [Fintype { v : DecompQuotient K K g // Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' }]
    [Fintype { w : DecompQuotient K K g⁻¹ // Quotient.mk (quatDoubleCosetSetoid D K) (q'.out * (w.out : D.QuatAdelic) * g⁻¹) = q }] :
    (D.stabProjCard K q.out : ℂ)⁻¹ *
        ∑ v : { v : DecompQuotient K K g // Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' },
          peterssonPair D k f₁ f₂ (q.out * (v.1.out : D.QuatAdelic) * g) q.out =
      (D.stabProjCard K q'.out : ℂ)⁻¹ *
        ∑ w : { w : DecompQuotient K K g⁻¹ // Quotient.mk (quatDoubleCosetSetoid D K) (q'.out * (w.out : D.QuatAdelic) * g⁻¹) = q },
          peterssonPair D k f₁ f₂ q'.out (q'.out * (w.1.out : D.QuatAdelic) * g⁻¹) := by
  classical
  obtain ⟨e₁, he₁⟩ := doubleCosetFiberExists D K g q q'; obtain ⟨e₂', he₂'⟩ := doubleCosetFiberExists D K g⁻¹ q' q
  obtain ⟨eInv, heInv⟩ := doubleCosetLiftInv_exists D K g q q'; let e := (e₁.trans eInv).trans e₂'.symm
  have := finite_cosetStab_quot D hdef K hopen hcpt q'.out; have := finite_cosetStab_quot D hdef K hopen hcpt q.out
  have : Fintype (D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)) := Fintype.ofFinite _
  have : Fintype (D.cosetStab K q.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q.out)) := Fintype.ofFinite _
  have hc₁ : (D.stabProjCard K q.out : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (stabProjCard_pos D hdef K hopen hcpt q.out).ne'
  have hc₂ : (D.stabProjCard K q'.out : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (stabProjCard_pos D hdef K hopen hcpt q'.out).ne'
  have hpt (p) : peterssonPair D k f₁ f₂ (q.out * (p.1.1.out : D.QuatAdelic) * g) q.out =
      peterssonPair D k f₁ f₂ q'.out (q'.out * ((e p).1.1.out : D.QuatAdelic) * g⁻¹) := by
    obtain ⟨u₁, hu₁⟩ := he₁ p.1 p.2; let p' := e p; obtain ⟨u₂, hu₂⟩ := he₂' p'.1 p'.2
    let x := e₁ p; let y := eInv x
    have hy : e₂' (p'.1, p'.2) = y := e₂'.apply_symm_apply y
    have hinv : x.1 = y.1⁻¹ := by rw [show y = eInv x from rfl, heInv x, inv_inv]
    obtain ⟨z, hz⟩ := out_inv_eq_inv_out_mul D K y.1; have hzK := diagEmb_centerUnitsIn D K z.2
    have h1 : D.diagEmb x.1.out * q'.out = (D.diagEmb y.1.out)⁻¹ * (q'.out * D.diagEmb z.1) := by
      rw [hinv, hz, map_mul, map_inv, mul_assoc (D.diagEmb y.1.out)⁻¹ _ q'.out, ← hzK.2 q'.out]
    rw [← peterssonPair_mul_left hcpt hf₁ u₁.2, ← hu₁, h1, ← peterssonPair_diagEmb D hdef hk K hf₁ hf₂ y.1.out _ q.out,
      show D.diagEmb y.1.out * ((D.diagEmb y.1.out)⁻¹ * (q'.out * D.diagEmb z.1)) = q'.out * D.diagEmb z.1 by group,
      peterssonPair_mul_left hcpt hf₁ hzK.1, show y = e₂' (p'.1, p'.2) from hy.symm, hu₂, peterssonPair_mul_right hf₂ u₂.2]
  have hM : (D.stabProjCard K q'.out : ℂ) *
        ∑ v : { v : DecompQuotient K K g // Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' },
          peterssonPair D k f₁ f₂ (q.out * (v.1.out : D.QuatAdelic) * g) q.out =
      (D.stabProjCard K q.out : ℂ) *
        ∑ w : { w : DecompQuotient K K g⁻¹ // Quotient.mk (quatDoubleCosetSetoid D K) (q'.out * (w.out : D.QuatAdelic) * g⁻¹) = q },
          peterssonPair D k f₁ f₂ q'.out (q'.out * (w.1.out : D.QuatAdelic) * g⁻¹) := by
    simp only [QuatAlg.stabProjCard]
    rw [← sum_prod_fst (B := D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)),
        ← sum_prod_fst (B := D.cosetStab K q.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q.out))]
    exact Fintype.sum_equiv e _ _ hpt
  have h := congrArg ((D.stabProjCard K q.out : ℂ)⁻¹ * (D.stabProjCard K q'.out : ℂ)⁻¹ * ·) hM
  rwa [mul_assoc, inv_mul_cancel_left₀ hc₂, mul_assoc, mul_left_comm _ (D.stabProjCard K q.out : ℂ), inv_mul_cancel_left₀ hc₁] at h

/-- Adjointness of `quatHeckeOp g K` with respect to `definitePetersson` for `2 ≤ k`. -/
theorem definitePetersson_quatHeckeOp_adjoint (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    {f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf₁ : f₁ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K)
    (hf₂ : f₂ ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) :
    definitePetersson D k K (quatHeckeOp g K f₁) f₂ =
      ((finIdeleNorm (D.adelicNrd g)) ^ (2 - (k : ℤ)) : ℂ) *
        definitePetersson D k K f₁ (quatHeckeOp g⁻¹ K f₂) := by
  classical
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen
  have := finite_decompQuotient_quat hopen hcpt g; have := finite_decompQuotient_quat hopen hcpt g⁻¹
  have : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  have : Fintype (DecompQuotient K K g) := Fintype.ofFinite _; have : Fintype (DecompQuotient K K g⁻¹) := Fintype.ofFinite _
  rw [definitePetersson_left_expand D k K hcpt g f₁ f₂, definitePetersson_right_expand D k K g f₁ f₂]; congr 1
  have hfib (g' : D.QuatAdelic) [Fintype (DecompQuotient K K g')] (F_val : QuatDoubleCoset D K → D.QuatAdelic → ℂ)
      (q : QuatDoubleCoset D K) : (∑ v : DecompQuotient K K g', F_val q (q.out * (v.out : D.QuatAdelic) * g')) =
        ∑ q' : QuatDoubleCoset D K, ∑ v : { v : DecompQuotient K K g' //
          Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g') = q' },
            F_val q (q.out * (v.1.out : D.QuatAdelic) * g') :=
    ((Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun v : DecompQuotient K K g' ↦
      Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g'))) _ _ fun _ ↦ rfl).symm).trans (Fintype.sum_sigma _)
  simp_rw [hfib g (fun q x ↦ peterssonPair D k f₁ f₂ x q.out), hfib g⁻¹ (fun q' y ↦ peterssonPair D k f₁ f₂ q'.out y)]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦
    definitePetersson_fiber_eq D hdef hk K hopen hcpt g hf₁ hf₂ q q'

end Lib.HilbertGalois
