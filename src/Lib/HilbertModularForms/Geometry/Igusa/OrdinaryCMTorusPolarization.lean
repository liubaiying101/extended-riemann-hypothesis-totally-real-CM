module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusBase
import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusAlpha
import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusHermitian
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Prime-to-`p` Polarization Data for Ordinary CM Tori

Combines `exists_alpha_good` and `isHermitianAction_stdIntegralLattice` with the relative-different
coprimality bound (`Δ₀ = c^2 - 4 q^b` coprime to `p`) to prove `exists_cmPolarizationData` for
every narrow ideal class `cl : NarrowClassGroup F`, uniformly for `p = 2` and `p ∣ d_F`.
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Ideal Submodule
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- For every narrow ideal class `cl : NarrowClassGroup F`, the ordinary CM field `K` admits
a `𝒫`-polarized CM torus `A_K` with prime-to-`p` polarization degree (via weak approximation
canceling `v_𝔭(𝔡_F)` and the `DR80 L3187` prime-to-`p` isogeny). -/
theorem exists_cmPolarizationData (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (cl : NarrowClassGroup F) :
    Nonempty (CMPolarizationData P hv cl) := by
  obtain ⟨α, hα_pos, hα_int, J, hJ_cop, hJ_mem⟩ := exists_alpha_good P hv
  obtain ⟨β, hβ⟩ := P.exists_beta_star_eq_one_sub
  let vK := NumberField.integralBasis P.CMField
  let L := stdIntegralLattice P hv
  let B_K := stdIntegralBasis P hv
  have hL_span : L = Submodule.span ℤ (Set.range B_K) := stdIntegralLattice_eq_span P hv
  have hfull : New.IsFullRankLattice L := fullRank_stdIntegralLattice P hv
  let B := cmHermitianForm P hv α
  have hHerm : New.ThetaTori.IsHermitianAction L B (cmAction P hv) β :=
    isHermitianAction_stdIntegralLattice P hv hα_pos hα_int hβ
  let ξ : P.CMField := AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot)
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have h := congrArg (fun z ↦ (ordinaryCMType P hv (Classical.arbitrary _) z).im) h0
    rw [map_zero, Complex.zero_im, map_mul, ordinaryCMType_comp_of, Complex.mul_im,
      embedding_im_eq_zero, zero_mul, add_zero] at h
    exact (hα_pos (Classical.arbitrary _)).ne' h
  let Δ₀ : 𝓞 F := P.c ^ 2 - 4 * (P.qPow : 𝓞 F)
  have hΔ₀_cop : Ideal.span {Δ₀} ⊔ Ideal.span {(p : 𝓞 F)} = ⊤ := by
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (-(u : 𝓞 F ⧸ pPowIdeal F p n))
    have hcd : P.c * d - 1 ∈ Ideal.span {(p : 𝓞 F)} := by
      have h1 : P.c * d - 1 ∈ pPowIdeal F p n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, P.c_mod_pPow, hd]; simp
      have hle : pPowIdeal F p n ≤ Ideal.span {(p : 𝓞 F)} :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
          rw [show (p : 𝓞 F) ^ n = (p : 𝓞 F) * (p : 𝓞 F) ^ (n - 1) by
            rw [← pow_succ', Nat.sub_add_cancel P.hn]]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton (p : 𝓞 F)))))
      exact hle h1
    have hq_mem : (P.qPow : 𝓞 F) ∈ Ideal.span {(p : 𝓞 F)} := by
      rw [OrdinaryCMParams.qPow, Nat.cast_pow, show (p : 𝓞 F) ^ (r * P.b) =
        (p : 𝓞 F) * (p : 𝓞 F) ^ (r * P.b - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (P.hn.trans P.hn_le_rb)]]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton (p : 𝓞 F)))
    have h1 : (1 : 𝓞 F) ∈ Ideal.span {Δ₀} ⊔ Ideal.span {(p : 𝓞 F)} := by
      have heq : (1 : 𝓞 F) = Δ₀ * d ^ 2 +
          (4 * (P.qPow : 𝓞 F) * d ^ 2 - (P.c * d + 1) * (P.c * d - 1)) := by
        dsimp [Δ₀]; ring
      rw [heq]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_singleton Δ₀)))) (Ideal.mem_sup_right ?_)
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hq_mem))
        (Ideal.mul_mem_left _ _ hcd)
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hD_KF_mem : P.frobRootInt - star P.frobRootInt ∈ differentIdeal (𝓞 F) (𝓞 P.CMField) := by
    have hadj : Algebra.adjoin F {(P.frobRootInt : P.CMField)} = ⊤ :=
      (AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).adjoin_gen_eq_top
    have hder := aeval_derivative_mem_differentIdeal (𝓞 F) F P.CMField P.frobRootInt hadj
    have hmin : minpoly (𝓞 F) P.frobRootInt = P.weilPolyInt := by
      have hminF : minpoly F (P.frobRootInt : P.CMField) = P.weilPoly :=
        (minpoly.eq_of_irreducible_of_monic P.irreducible_weilPoly (by
          dsimp [OrdinaryCMParams.weilPoly]
          rw [Polynomial.aeval_def]
          have hfrob : (P.frobRootInt : P.CMField) = P.frobRoot := rfl
          rw [hfrob]
          simpa using P.frobRoot_sq_add) (by
          dsimp [OrdinaryCMParams.weilPoly]; monicity!)).symm
      have hmap : (minpoly (𝓞 F) P.frobRootInt).map (algebraMap (𝓞 F) F) =
          P.weilPolyInt.map (algebraMap (𝓞 F) F) := by
        rw [← minpoly.isIntegrallyClosed_eq_field_fractions F P.CMField
          (IsIntegralClosure.isIntegral (𝓞 F) P.CMField P.frobRootInt)]
        dsimp [OrdinaryCMParams.weilPolyInt, OrdinaryCMParams.weilPoly] at hminF ⊢
        simpa using hminF
      exact Polynomial.map_injective _ (IsFractionRing.injective (𝓞 F) F) hmap
    rw [hmin, OrdinaryCMParams.weilPolyInt, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_X_sq, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero] at hder
    have hval : Polynomial.aeval P.frobRootInt
        (Polynomial.C (2 : 𝓞 F) * Polynomial.X + Polynomial.C P.c) =
        P.frobRootInt - star P.frobRootInt :=
      Subtype.ext <| by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_ofNat]
        change 2 * P.frobRoot + AdjoinRoot.of P.weilPoly (P.c : F) =
          P.frobRoot - P.conjHom (AdjoinRoot.root P.weilPoly)
        rw [OrdinaryCMParams.conjHom, AdjoinRoot.liftAlgHom_root]
        ring
    rwa [hval] at hder
  have hδ_sq : (P.frobRootInt - star P.frobRootInt) ^ 2 = algebraMap (𝓞 F) (𝓞 P.CMField) Δ₀ :=
    Subtype.ext <| by
      change (P.frobRoot - P.conjHom (AdjoinRoot.root P.weilPoly)) ^ 2 =
        AdjoinRoot.of P.weilPoly (P.c ^ 2 - 4 * P.qPow : F)
      rw [OrdinaryCMParams.conjHom, AdjoinRoot.liftAlgHom_root, map_sub, map_pow, map_mul, map_ofNat]
      linear_combination 4 * P.frobRoot_sq_add
  have hD_KF_cop : differentIdeal (𝓞 F) (𝓞 P.CMField) ⊔ Ideal.span {(p : 𝓞 P.CMField)} = ⊤ := by
    have h1 : (1 : 𝓞 F) ∈ Ideal.span {Δ₀} ⊔ Ideal.span {(p : 𝓞 F)} := by rw [hΔ₀_cop]; trivial
    obtain ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩ := Submodule.mem_sup.mp h1
    obtain ⟨k₁, rfl⟩ := Ideal.mem_span_singleton.mp ha₁
    obtain ⟨k₂, rfl⟩ := Ideal.mem_span_singleton.mp ha₂
    have hmem : (1 : 𝓞 P.CMField) ∈ differentIdeal (𝓞 F) (𝓞 P.CMField) ⊔ Ideal.span {(p : 𝓞 P.CMField)} := by
      have h1' := congrArg (algebraMap (𝓞 F) (𝓞 P.CMField)) ha_eq
      rw [map_one, map_add, map_mul, map_mul, map_natCast, ← hδ_sq] at h1'
      rw [← h1']
      refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
      · rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hD_KF_mem
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton (p : 𝓞 P.CMField)))
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  let N₁ : ℕ := Ideal.absNorm J
  let N₂ : ℕ := Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 P.CMField))
  let N₃ : ℕ := Ideal.absNorm (Ideal.span {Δ₀})
  let polDeg : ℕ := N₁ * N₂ * N₃
  have hp_ndvd : ¬ p ∣ polDeg := by
    have h1 := not_dvd_absNorm_of_isCoprime P.hp hJ_cop
    have h2 := not_dvd_absNorm_of_isCoprime P.hp hD_KF_cop
    have h3 := not_dvd_absNorm_of_isCoprime P.hp hΔ₀_cop
    intro hdvd
    rcases P.hp.dvd_mul.mp hdvd with h12 | h3'
    · rcases P.hp.dvd_mul.mp h12 with h1' | h2'
      · exact h1 h1'
      · exact h2 h2'
    · exact h3 h3'
  refine ⟨⟨L, α, β, polDeg, hp_ndvd, fun z hz ↦ ?_, hfull, hHerm⟩⟩
  have hz_int (i) : ∃ n : ℤ, B.riemannForm z (B_K i) = n :=
    hz (B_K i) (by rw [hL_span]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose nz hnz using hz_int
  let w_K : P.CMField := ∑ i, (nz i : ℚ) • vK.traceDual i
  let z_K : P.CMField := star (w_K / (-ξ))
  have hz_eq : z = cmEmbed P hv z_K := by
    have hdiff_riem : ∀ i, B.riemannForm (z - cmEmbed P hv z_K) (B_K i) = 0 := fun i ↦ by
      rw [map_sub, LinearMap.sub_apply, hnz i, show B_K i = cmEmbed P hv (vK i) from by
        simp [B_K, stdIntegralBasis, vK], cmHermitianForm_riemannForm,
        show -(AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot)) * star z_K = w_K from by
          simp [z_K, ξ, mul_div_cancel₀ _ (neg_ne_zero.mpr hξ_ne)]]
      simp [w_K, map_sum, Finset.sum_mul, (Algebra.trace ℚ P.CMField).map_smul,
        Module.Basis.trace_traceDual_mul]
    have hzero : ∀ y : CMVec F, B.riemannForm (z - cmEmbed P hv z_K) y = 0 := fun y ↦ by
      rw [← B_K.sum_repr y, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hdiff_riem i, smul_zero]
    by_contra hne
    have hpos_riem := (New.isPosRiemann_of_re_pos hHerm.pos).riemannForm_pos _ (sub_ne_zero.mpr hne)
    rw [hzero] at hpos_riem
    exact lt_irrefl 0 hpos_riem
  have hw_K_eq : w_K = -ξ * star z_K := by simp [z_K, mul_div_cancel₀ _ (neg_ne_zero.mpr hξ_ne)]
  have hw_dual : ∀ y : 𝓞 P.CMField, ∃ n : ℤ, Algebra.trace ℚ P.CMField (w_K * y) = n := fun y ↦ by
    have := hz (cmEmbed P hv (y : P.CMField)) ((mem_stdIntegralLattice P hv _).mpr ⟨y, rfl⟩)
    rw [hz_eq, cmHermitianForm_riemannForm, ← hw_K_eq] at this
    exact_mod_cast this
  have hN₁_mem : (N₁ : 𝓞 F) ∈ J := Ideal.absNorm_mem J
  obtain ⟨d₁, hd₁, hd₁_eq⟩ := hJ_mem (N₁ : 𝓞 F) hN₁_mem
  have htr_F (y : 𝓞 P.CMField) :
      ∃ r : 𝓞 F, (r : F) = Algebra.trace F P.CMField
        (-(P.frobRoot - star P.frobRoot) * star ((N₁ : P.CMField) * z_K) * y) := by
    let u₀ : F := Algebra.trace F P.CMField (-(P.frobRoot - star P.frobRoot) * star z_K * y)
    have hαu_dual : α * u₀ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (by simp)]
      intro a ha
      obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨n, hn⟩ := hw_dual (algebraMap (𝓞 F) (𝓞 P.CMField) x * y)
      rw [Algebra.traceForm_apply]
      have heq : Algebra.trace F P.CMField
          (w_K * (algebraMap (𝓞 F) (𝓞 P.CMField) x * y : 𝓞 P.CMField)) = (x : F) * (α * u₀) := by
        have hmul : ((algebraMap (𝓞 F) (𝓞 P.CMField) x * y : 𝓞 P.CMField) : P.CMField) =
            algebraMap F P.CMField (x : F) * (y : P.CMField) := rfl
        rw [hmul, hw_K_eq]
        dsimp [ξ, u₀]
        have hα : AdjoinRoot.of P.weilPoly α = algebraMap F P.CMField α := rfl
        have hx' : AdjoinRoot.of P.weilPoly (x : F) = algebraMap F P.CMField (x : F) := rfl
        rw [hα, hx', show -(algebraMap F P.CMField α * (P.frobRoot - star P.frobRoot)) * star z_K *
            (algebraMap F P.CMField (x : F) * y) =
            algebraMap F P.CMField (α * (x : F)) *
              (-(P.frobRoot - star P.frobRoot) * star z_K * y) by rw [map_mul]; ring,
          ← Algebra.smul_def, (Algebra.trace F P.CMField).map_smul, Algebra.smul_def]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        ring
      have htr_q : Algebra.trace ℚ F ((α * u₀) * (algebraMap (𝓞 F) F x)) = n := by
        rw [mul_comm, ← heq, Algebra.trace_trace]; exact hn
      exact ⟨n, by simp [htr_q]⟩
    rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)),
      ← coeIdeal_differentIdeal ℤ ℚ F] at hαu_dual
    have hmem := (FractionalIdeal.mem_inv_iff (by simpa using differentIdeal_ne_bot)).mp
      hαu_dual (d₁ : F) (FractionalIdeal.mem_coeIdeal_of_mem _ hd₁)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hmem
    refine ⟨r, ?_⟩
    have hu_eq : Algebra.trace F P.CMField
        (-(P.frobRoot - star P.frobRoot) * star ((N₁ : P.CMField) * z_K) * y) =
        (N₁ : F) * u₀ := by
      have hN₁_star : star (N₁ : P.CMField) = (N₁ : P.CMField) := by simp
      rw [show -(P.frobRoot - star P.frobRoot) * star ((N₁ : P.CMField) * z_K) * y =
        algebraMap F P.CMField (N₁ : F) * (-(P.frobRoot - star P.frobRoot) * star z_K * y) by
        rw [star_mul, hN₁_star]; simp; ring,
        ← Algebra.smul_def, (Algebra.trace F P.CMField).map_smul, Algebra.smul_def]
      rfl
    have hd₁_eq' : (N₁ : F) = α * (d₁ : F) := by simpa using hd₁_eq
    rw [hu_eq, hd₁_eq', NumberField.RingOfIntegers.coe_eq_algebraMap, hr]
    ring
  have hrel_dual : -(P.frobRoot - star P.frobRoot) * star ((N₁ : P.CMField) * z_K) ∈
      Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 P.CMField) P.CMField) := by
    rw [Submodule.mem_traceDual]
    intro y hy
    obtain ⟨y₀, rfl⟩ := Submodule.mem_one.mp hy
    obtain ⟨r, hr⟩ := htr_F y₀
    rw [Algebra.traceForm_apply]
    exact ⟨r, by simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hr⟩
  have hN₂_mem : (N₂ : 𝓞 P.CMField) ∈ differentIdeal (𝓞 F) (𝓞 P.CMField) := Ideal.absNorm_mem _
  have hdiv_mem : ((N₂ : 𝓞 P.CMField) : P.CMField) ∈
      (1 / Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 P.CMField) P.CMField) :
        Submodule (𝓞 P.CMField) P.CMField) := by
    rw [← coeSubmodule_differentIdeal (𝓞 F) F]
    exact ⟨N₂, hN₂_mem, rfl⟩
  have hN₁₂ : -(P.frobRoot - star P.frobRoot) * star ((N₁ * N₂ : P.CMField) * z_K) ∈
      (1 : Submodule (𝓞 P.CMField) P.CMField) := by
    have h := Submodule.mem_div_iff_forall_mul_mem.mp hdiv_mem _ hrel_dual
    convert h using 1
    have hN₂_star : star (N₂ : P.CMField) = (N₂ : P.CMField) := by simp
    rw [star_mul', star_mul', hN₂_star]; simp; ring
  obtain ⟨u₁₂, hu₁₂⟩ := Submodule.mem_one.mp hN₁₂
  have hN₃_mem : (N₃ : 𝓞 F) ∈ Ideal.span {Δ₀} := Ideal.absNorm_mem _
  obtain ⟨k₃, hk₃⟩ := Ideal.mem_span_singleton.mp hN₃_mem
  have hstar_mem : star ((polDeg : P.CMField) * z_K) ∈ (1 : Submodule (𝓞 P.CMField) P.CMField) := by
    have heq : star ((polDeg : P.CMField) * z_K) =
        ((-(P.frobRootInt - star P.frobRootInt) * algebraMap (𝓞 F) (𝓞 P.CMField) k₃ * u₁₂ :
          𝓞 P.CMField) : P.CMField) := by
      have hk₃' := congrArg (fun x : 𝓞 F ↦ algebraMap F P.CMField (x : F)) hk₃
      simp only [map_mul, map_natCast] at hk₃'
      have hδ_eq : (P.frobRoot - star P.frobRoot) ^ 2 = algebraMap F P.CMField (Δ₀ : F) := by
        have h := congrArg (algebraMap (𝓞 P.CMField) P.CMField) hδ_sq
        simp only [map_pow, map_sub] at h
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 P.CMField) P.CMField,
          IsScalarTower.algebraMap_apply (𝓞 F) F P.CMField] at h
        exact h
      have hN₁₂₃_star : star (polDeg : P.CMField) = (polDeg : P.CMField) := by simp
      calc star ((polDeg : P.CMField) * z_K)
        _ = (polDeg : P.CMField) * star z_K := by rw [star_mul', hN₁₂₃_star]
        _ = (N₃ : P.CMField) * ((N₁ * N₂ : P.CMField) * star z_K) := by simp [polDeg]; ring
        _ = (algebraMap F P.CMField (Δ₀ : F) * algebraMap F P.CMField (k₃ : F)) *
            ((N₁ * N₂ : P.CMField) * star z_K) := by rw [← hk₃']
        _ = ((P.frobRoot - star P.frobRoot) ^ 2 * algebraMap F P.CMField (k₃ : F)) *
            ((N₁ * N₂ : P.CMField) * star z_K) := by rw [← hδ_eq]
        _ = -(P.frobRoot - star P.frobRoot) * algebraMap F P.CMField (k₃ : F) *
            (-(P.frobRoot - star P.frobRoot) * star ((N₁ * N₂ : P.CMField) * z_K)) := by
          have h1 : star (N₁ : P.CMField) = (N₁ : P.CMField) := by simp
          have h2 : star (N₂ : P.CMField) = (N₂ : P.CMField) := by simp
          rw [star_mul', star_mul', h1, h2]; ring
        _ = _ := by rw [← hu₁₂]; simp only [map_mul, map_neg, map_sub]; rfl
    exact Submodule.mem_one.mpr ⟨_, heq.symm⟩
  obtain ⟨w_res, hw_res⟩ := Submodule.mem_one.mp hstar_mem
  refine (mem_stdIntegralLattice P hv _).mpr ⟨star w_res, ?_⟩
  have hw_res' := congrArg star hw_res
  rw [star_star] at hw_res'
  change cmEmbed P hv (star (w_res : P.CMField)) = polDeg • z
  rw [hw_res', hz_eq]
  ext w; simp [cmEmbed]

end Lib.HilbertModularForms.Geometry.Igusa
