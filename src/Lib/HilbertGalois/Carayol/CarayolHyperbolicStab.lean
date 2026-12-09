module

public import Lib.HilbertGalois.Carayol.CarayolComplexCurve
import Lib.HilbertGalois.Carayol.CarayolHyperbolic1D
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Existence of Commuting Hyperbolic Stabilizer Elements in `Γ_c`

Proves `exists_hyperbolic_mem_centralizer_gammaStab`: for `[F : ℚ] ≥ 2`,
`D.IsIndefiniteCurveQuat τ₀`, an open level `K`, and any `δ ∈ Dˣ⁺` such that
`D.toGL2Real τ₀ hsplit δ` is hyperbolic, there exists `η ∈ gammaStab D τ₀ K c_rep`
commuting with `δ` such that `D.toGL2Real τ₀ hsplit η` is hyperbolic.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField Polynomial

namespace Lib.HilbertGalois.Carayol

section HyperbolicStab

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Commuting Hyperbolic Element in `Γ_c`**: if `δ ∈ Dˣ⁺` is hyperbolic at `τ₀`, then some
`η ∈ gammaStab D τ₀ K c_rep` commutes with `δ` and is hyperbolic at `τ₀`. -/
theorem exists_hyperbolic_mem_centralizer_gammaStab {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (c_rep : D.QuatAdelic) {δ : D.plusGroup τ₀}
    (hhyp : (D.toGL2Real τ₀ hsplit δ.1).IsHyperbolic) :
    ∃ η : gammaStab D τ₀ K c_rep,
      η.1 * δ = δ * η.1 ∧ (D.toGL2Real τ₀ hsplit η.1.1).IsHyperbolic := by
  let p := Polynomial.X ^ 2 - Polynomial.C (D.trd δ.1.1) * Polynomial.X + Polynomial.C (D.nrd δ.1.1)
  have : Fact (Irreducible p) := ⟨hyperbolic_irred_charpoly hF hindef hsplit hhyp⟩
  have : Module.Finite F (AdjoinRoot p) :=
    (AdjoinRoot.powerBasis (Fact.out (p := Irreducible p)).ne_zero).finite
  have : NumberField (AdjoinRoot p) :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot p)).injective
      to_finiteDimensional := Module.Finite.trans F (AdjoinRoot p) }
  let E := AdjoinRoot p
  have hδ_poly : Polynomial.aeval δ.1.1 p = 0 := by
    simp only [p, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rcases δ.1.1 with ⟨a₀, a₁, a₂, a₃⟩
    ext <;> simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, pow_two,
      show (2 : D.Carrier) = ⟨2, 0, 0, 0⟩ from rfl] <;> ring
  let embE : E →ₐ[F] D.Carrier :=
    { toRingHom := Ideal.Quotient.lift (Ideal.span {p}) (Polynomial.aeval δ.1.1).toRingHom fun q hq ↦ by
        rcases Ideal.mem_span_singleton.mp hq with ⟨y, rfl⟩
        rw [map_mul, show (Polynomial.aeval δ.1.1).toRingHom p = Polynomial.aeval δ.1.1 p from rfl,
          hδ_poly, zero_mul]
      commutes' := fun r ↦
        (Ideal.Quotient.lift_mk (Ideal.span {p}) (Polynomial.aeval δ.1.1).toRingHom _).trans (by simp) }
  have hδr : δ.1.1 = embE (AdjoinRoot.root p) :=
    ((Ideal.Quotient.lift_mk (Ideal.span {p}) (Polynomial.aeval δ.1.1).toRingHom _).trans (by simp)).symm
  obtain ⟨u₀, hu₀⟩ := exists_unit_not_pow_in_base hsplit hhyp (p := p) rfl
  let e_E := Module.finBasis ℤ (𝓞 E)
  obtain ⟨N, hN, hN_int⟩ := exists_pos_nat_mul_mem_int
    (fun p : _ × Fin 4 ↦ coordQuat p.2 (embE (e_E p.1 : E)))
  have hbox_mem (u : (𝓞 E)ˣ) :
      D.diagEmb (Units.map embE.toMonoidHom (Units.map (algebraMap (𝓞 E) E).toMonoidHom u)) ∈
        {c : D.QuatAdelic |
          (∀ i : Fin 4, (N : New.𝔸f F) * coordQuat i c.val ∈ New.Ô F) ∧
          (∀ i : Fin 4, (N : New.𝔸f F) * coordQuat i c⁻¹.val ∈ New.Ô F)} := by
    have hcoord (v : (𝓞 E)) (i : Fin 4) :
        (N : New.𝔸f F) * coordQuat i (quatMap (algebraMap F (New.𝔸f F)) (embE (v : E))) ∈ New.Ô F := by
      have hsum : (v : E) = ∑ j, (e_E.repr v j : ℤ) • (e_E j : E) := by
        have hv := (e_E.sum_repr v).symm
        simpa [map_sum, Algebra.smul_def] using congrArg (algebraMap (𝓞 E) E) hv
      have hcoord_eq : coordQuat i (quatMap (algebraMap F (New.𝔸f F)) (embE (v : E))) =
          algebraMap F (New.𝔸f F) (coordQuat i (embE (v : E))) := by
        fin_cases i <;> rfl
      rw [hcoord_eq, ← map_natCast (algebraMap F (New.𝔸f F)), ← map_mul]
      refine New.algebraMap_mem_Ô.mpr ?_
      let φc : D.Carrier →+ F :=
        { toFun := coordQuat i, map_zero' := by fin_cases i <;> rfl, map_add' := fun x y ↦ by fin_cases i <;> rfl }
      have hlin : coordQuat i (embE (v : E)) = ∑ j, (e_E.repr v j : F) * coordQuat i (embE (e_E j : E)) := by
        change φc (embE (v : E)) = _
        rw [hsum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
      rw [hlin, Finset.mul_sum, show ∑ j, (N : F) * ((e_E.repr v j : F) * coordQuat i (embE (e_E j : E))) =
        ∑ j, (e_E.repr v j : F) * ((N : F) * coordQuat i (embE (e_E j : E))) from
        Finset.sum_congr rfl fun j _ ↦ by ring]
      exact IsIntegral.sum _ fun j _ ↦ (isIntegral_intCast _).mul (hN_int (j, i))
    exact ⟨fun i ↦ hcoord u.1 i, fun i ↦ hcoord u⁻¹.1 i⟩
  let B : Set D.QuatAdelic := {c : D.QuatAdelic |
    (∀ i : Fin 4, (N : New.𝔸f F) * coordQuat i c.val ∈ New.Ô F) ∧
    (∀ i : Fin 4, (N : New.𝔸f F) * coordQuat i c⁻¹.val ∈ New.Ô F)}
  have hB_cpt : IsCompact B := isCompact_quatAdelic_box D hN hN
  let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have h_cont_mul (a₀ b₀ : D.QuatAdelic) : Continuous fun x : D.QuatAdelic ↦ a₀ * x * b₀ := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    have heq : (fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (a₀ * x * b₀)) =
        fun x ↦ (a₀.val * x.val * b₀.val, MulOpposite.op (b₀⁻¹.val * x⁻¹.val * a₀⁻¹.val)) :=
      funext fun x ↦ Prod.ext rfl (congrArg MulOpposite.op (by simp only [mul_inv_rev, Units.val_mul, mul_assoc]))
    change Continuous fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (a₀ * x * b₀); rw [heq]
    exact ((continuous_const.mul (continuous_fst.comp Units.isInducing_embedProduct.continuous)).mul
      continuous_const).prodMk (MulOpposite.continuous_op.comp ((continuous_const.mul
      (MulOpposite.continuous_unop.comp (continuous_snd.comp Units.isInducing_embedProduct.continuous))).mul
      continuous_const))
  let C_c : Set D.QuatAdelic := (fun x : D.QuatAdelic ↦ c_rep⁻¹ * x * c_rep) '' B
  have hC_cpt : IsCompact C_c := hB_cpt.image (h_cont_mul c_rep⁻¹ c_rep)
  obtain ⟨T, _, hT_fin, hT_cov⟩ := hC_cpt.elim_finite_subcover_image
    (fun t _ ↦ hKo.preimage (by simpa only [mul_one] using h_cont_mul t⁻¹ 1))
    fun t ht ↦ Set.mem_biUnion ht (by change t⁻¹ * t ∈ K; rw [inv_mul_cancel]; exact K.one_mem)
  let mkQ (u : (𝓞 E)ˣ) : D.Carrierˣ :=
    Units.map embE.toMonoidHom (Units.map (algebraMap (𝓞 E) E).toMonoidHom u)
  let seq (n : ℕ) : D.QuatAdelic := c_rep⁻¹ * D.diagEmb (mkQ (u₀ ^ n)) * c_rep
  have hseq_mem (n : ℕ) : ∃ t ∈ hT_fin.toFinset, t⁻¹ * seq n ∈ K := by
    obtain ⟨t, ht, htn⟩ := Set.mem_iUnion₂.mp (hT_cov ⟨_, hbox_mem (u₀ ^ n), rfl⟩)
    exact ⟨t, hT_fin.mem_toFinset.mpr ht, htn⟩
  choose t ht_fin ht_mem using hseq_mem
  have _ : Finite ↥hT_fin.toFinset := hT_fin.toFinset.finite_toSet
  obtain ⟨a, b, hab, heq_t⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨t n, ht_fin n⟩ : ↥hT_fin.toFinset))
  replace heq_t : t a = t b := congrArg Subtype.val heq_t
  let a' := min a b; let b' := max a b
  have ha'b' : a' < b' := min_lt_max.mpr hab
  have heq_t' : t a' = t b' := by rcases le_total a b with h | h <;> simp [a', b', h, heq_t]
  have hmem_pair (n : ℕ) : (t n)⁻¹ * seq n ∈ K := ht_mem n
  let m : ℕ := b' - a'
  have hm_pos : 0 < m := Nat.sub_pos_of_lt ha'b'
  have hseq_sub : seq m = ((t a')⁻¹ * seq a')⁻¹ * ((t b')⁻¹ * seq b') := by
    have hpow : (u₀ ^ a')⁻¹ * u₀ ^ b' = u₀ ^ m :=
      inv_mul_eq_of_eq_mul (by rw [← pow_add, show a' + m = b' from Nat.add_sub_of_le ha'b'.le])
    have hseq_mul : (seq a')⁻¹ * seq b' = seq m := by
      dsimp only [seq]
      have hmk : (mkQ (u₀ ^ a'))⁻¹ * mkQ (u₀ ^ b') = mkQ (u₀ ^ m) := by
        have hm1 : ∀ x : (𝓞 E)ˣ, mkQ x⁻¹ = (mkQ x)⁻¹ := fun x ↦ by simp [mkQ]
        have hm2 : ∀ x y : (𝓞 E)ˣ, mkQ (x * y) = mkQ x * mkQ y := fun x y ↦ by simp [mkQ]
        rw [← hm1, ← hm2, hpow]
      have h1 : (c_rep⁻¹ * D.diagEmb (mkQ (u₀ ^ a')) * c_rep)⁻¹ *
            (c_rep⁻¹ * D.diagEmb (mkQ (u₀ ^ b')) * c_rep) =
          c_rep⁻¹ * (D.diagEmb ((mkQ (u₀ ^ a'))⁻¹) * D.diagEmb (mkQ (u₀ ^ b'))) * c_rep := by
        rw [map_inv]; group
      rw [h1, ← map_mul, hmk]
    rw [← hseq_mul, ← heq_t']; group
  have hm_K : seq m ∈ K := hseq_sub ▸ K.mul_mem (K.inv_mem (hmem_pair a')) (hmem_pair b')
  let x_u : D.Carrierˣ := mkQ (u₀ ^ m)
  let u₂ : D.Carrierˣ := mkQ (u₀ ^ (2 * m))
  have hmkQ_mul (x y : (𝓞 E)ˣ) : mkQ (x * y) = mkQ x * mkQ y := by simp [mkQ]
  have hu₂_eq : u₂ = x_u ^ 2 := by
    dsimp only [u₂, x_u]; rw [two_mul, pow_add, hmkQ_mul, pow_two]
  have hu₂_plus : u₂ ∈ D.plusGroup τ₀ := by
    show 0 < realEmb τ₀ (D.nrd u₂.1)
    rw [hu₂_eq, pow_two, Units.val_mul, map_mul, map_mul, ← pow_two]
    have hne : realEmb τ₀ (D.nrd x_u.1) ≠ 0 := by
      intro h0
      have hn : D.nrd x_u.1 = 0 := (map_eq_zero_iff (realEmb τ₀) (realEmb τ₀).injective).mp h0
      exact (nrd_ne_zero_of_indefinite hF hindef (Units.ne_zero x_u)) hn
    exact sq_pos_of_ne_zero hne
  have hu₂_stab : ⟨u₂, hu₂_plus⟩ ∈ gammaStab D τ₀ K c_rep := by
    change seq (2 * m) ∈ K
    have h2m : seq (2 * m) = seq m * seq m := by
      dsimp only [seq]
      have h₂ : mkQ (u₀ ^ (2 * m)) = mkQ (u₀ ^ m) * mkQ (u₀ ^ m) := by
        simpa [u₂, x_u, pow_two] using hu₂_eq
      rw [h₂, map_mul]; group
    rw [h2m]; exact K.mul_mem hm_K hm_K
  refine ⟨⟨⟨u₂, hu₂_plus⟩, hu₂_stab⟩, ?_, ?_⟩
  · apply Subtype.ext; apply Units.ext
    change embE ((u₀ ^ (2 * m) : (𝓞 E)ˣ) : E) * δ.1.1 = δ.1.1 * embE ((u₀ ^ (2 * m) : (𝓞 E)ˣ) : E)
    rw [hδr, ← map_mul, ← map_mul, mul_comm]
  · let Mη := D.toGL2Real τ₀ hsplit u₂
    let Mδ := D.toGL2Real τ₀ hsplit δ.1
    have hcomm : Mη.val * Mδ.val = Mδ.val * Mη.val := by
      have h1 : embE ((u₀ ^ (2 * m) : (𝓞 E)ˣ) : E) * δ.1.1 =
          δ.1.1 * embE ((u₀ ^ (2 * m) : (𝓞 E)ˣ) : E) := by
        rw [hδr, ← map_mul, ← map_mul, mul_comm]
      have h2 : u₂ * δ.1 = δ.1 * u₂ := Units.ext h1
      simpa [Mη, Mδ] using congrArg (fun x : D.Carrierˣ ↦ (D.toGL2Real τ₀ hsplit x).val) h2
    let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Mη.val - (Mη.val.trace / 2) • 1
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Mδ.val - (Mδ.val.trace / 2) • 1
    have hC_tr : C₀ 1 1 = -C₀ 0 0 := by simp [C₀, Matrix.trace]; ring
    have hD_tr : D₀ 1 1 = -D₀ 0 0 := by simp [D₀, Matrix.trace]; ring
    have hCD : C₀ * D₀ = D₀ * C₀ := by
      simp only [C₀, D₀, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, hcomm, mul_comm (Mη.val.trace / 2)]
      abel
    let s₀ : ℝ := C₀ 0 0 * D₀ 0 0 + C₀ 0 1 * D₀ 1 0
    have hCD_eq : C₀ * D₀ = s₀ • 1 := by
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hCD
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hCD
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hCD
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hC_tr, hD_tr] at h01 h10 h11
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [s₀, Matrix.mul_apply, Fin.sum_univ_two, hC_tr, hD_tr] <;> linarith
    have hD_sq : D₀ * D₀ = (Mδ.val.discr / 4) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.discr_fin_two, Matrix.det_fin_two,
          Matrix.trace] <;> ring
    have hdet_C : C₀.det = -(Mη.val.discr / 4) := by
      simp [C₀, Matrix.det_fin_two, Matrix.discr_fin_two, Matrix.trace]; ring
    have hdet_D : D₀.det = -(Mδ.val.discr / 4) := by
      simp [D₀, Matrix.det_fin_two, Matrix.discr_fin_two, Matrix.trace]; ring
    have hdet_mul : C₀.det * D₀.det = s₀ ^ 2 := by
      calc C₀.det * D₀.det = (C₀ * D₀).det := (Matrix.det_mul C₀ D₀).symm
        _ = (s₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by rw [hCD_eq]
        _ = s₀ ^ 2 := by simp
    have hs_ne : s₀ ≠ 0 := by
      intro hs0
      have hCD0 : C₀ * D₀ = 0 := by rw [hCD_eq, hs0, zero_smul]
      have hC0 : (Mδ.val.discr / 4) • C₀ = 0 := by
        calc (Mδ.val.discr / 4) • C₀ = C₀ * ((Mδ.val.discr / 4) • 1) := by simp
          _ = C₀ * (D₀ * D₀) := by rw [hD_sq]
          _ = (C₀ * D₀) * D₀ := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hCD0, zero_mul]
      have hδ_pos : 0 < Mδ.val.discr := hhyp
      have hCz : C₀ = 0 := (smul_eq_zero.mp hC0).resolve_left (by linarith)
      have hMη_scal : Mη.val = (Mη.val.trace / 2) • 1 := sub_eq_zero.mp hCz
      have hdiscr0 : Mη.val.discr = 0 := by
        rw [Matrix.discr_fin_two, hMη_scal, Matrix.det_smul, Matrix.det_one, Matrix.trace_smul,
          Matrix.trace_one]; simp; ring
      obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit u₂
      have hpar : D.trd u₂.1 ^ 2 = 4 * D.nrd u₂.1 := (realEmb τ₀).injective (by
        have hd : realEmb τ₀ (D.trd u₂.1 ^ 2 - 4 * D.nrd u₂.1) = 0 := by
          rw [map_sub, map_pow, map_mul, map_ofNat, ← htr, ← hdet, Mη.val_det_apply,
            ← Matrix.discr_fin_two]; exact hdiscr0
        exact sub_eq_zero.mp (by simpa [map_sub, map_pow, map_mul, map_ofNat] using hd))
      obtain ⟨hcent, _⟩ := no_noncentral_parabolic_of_indefinite hF hindef hsplit hpar
      have hL_emb : (u₂ : D.Carrier) =
          embE ((algebraMap (𝓞 (AdjoinRoot p)) (AdjoinRoot p)) u₀ ^ (2 * m)) := by
        dsimp only [u₂, mkQ]; simp only [Units.coe_map, Units.val_pow_eq_pow_val, map_pow]; rfl
      have hR_emb : algebraMap F D.Carrier (D.trd u₂.1 / 2) = embE (algebraMap F E (D.trd u₂.1 / 2)) :=
        (embE.commutes _).symm
      exact hu₀ (2 * m) (by omega) ⟨_, (embE.injective (hL_emb.symm.trans (hcent.trans hR_emb))).symm⟩
    have hδ_pos : 0 < Mδ.val.discr := hhyp
    show 0 < Mη.val.discr
    nlinarith [sq_pos_of_ne_zero hs_ne, hdet_C, hdet_D, hdet_mul]

end HyperbolicStab

end Lib.HilbertGalois.Carayol
