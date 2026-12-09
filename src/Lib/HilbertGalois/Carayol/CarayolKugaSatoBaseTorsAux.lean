module

public import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseArc
import Lib.HilbertGalois.Carayol.CarayolKugaSatoPairingAux
import Lib.HilbertGalois.Carayol.CarayolLevelCoverOrbit
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality

/-!
# Torsion map and Weil pairing on a valuative arc

Given a `CarayolThetaFamily` `X` and a `CarayolTorusModel` `m` over `V : ValuationSubring ℂ`
whose lattice and Hermitian form match `(f_b, z_b)`, constructs the adelic torsion homomorphism
`ψ_y : (B(𝔸_f) ⧸ ℳ) →+ y.groupScheme(V)` and proves injectivity, the Weil-pairing commutator law
up to `η_x ∈ (Ô ℚ)ˣ`, and `CarayolHasSpanningCoords` at the closed point `x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OpaqueTorsionMap

private lemma carayol_exists_nsmul_mem_selfDual {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (u : carayolAdelicAlg D (cmCompositum F d)) :
    ∃ m₀ : ℕ, m₀ ≠ 0 ∧ m₀ • u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
  have _ : ContinuousAdd (carayolAdelicAlg D (cmCompositum F d)) := quat_continuousAdd
  have _ : ContinuousSMul (New.𝔸f (cmCompositum F d)) (carayolAdelicAlg D (cmCompositum F d)) :=
    carayolAdelicAlg_continuousSMul
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1).1
  obtain ⟨m₀, hm₀, hmu⟩ := New.exists_natCast_smul_mem_of_isCompact (cmCompositum F d)
    isCompact_singleton (hℳ_open.mem_nhds (carayolSelfDualAdelicLat 𝒪 d α Q b).zero_mem) (K := {u})
  refine ⟨m₀, hm₀, ?_⟩
  have h1 := hmu u rfl
  rwa [Nat.cast_smul_eq_nsmul (New.𝔸f (cmCompositum F d)) m₀ u] at h1

/-- Opaque-`X` adelic torsion map `ψ_y` on a valuative arc carrying a `CarayolTorusModel`, together
with injectivity, Weil-pairing commutator law at the closed point, and `CarayolHasSpanningCoords`. -/
theorem carayol_torsionMap_of_torusModel {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {P : CarayolPELDatum F D τ₀ (cmCompositum F d)} {Q : Finset ℕ} {b : ℕ → ℤ} {N₁ : ℕ}
    [Finite (carayolBaseDualQuot 𝒪 d P.α Q b N₁)]
    {Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P.α Q b N₁)}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : carayolBaseDualQuot 𝒪 d P.α Q b N₁ →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d (carayolBaseDualQuot 𝒪 d P.α Q b N₁) Lg Lev inclH S τ}
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hpos₀ : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hpos_ram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u (N₁ • v) = 1)
    (f_b : CarayolSignedFrame d e₀) (z_b : UpperHalfPlane)
    (B_fb : New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P.α Q b f_b z_b))
    (hB_fb : ∀ u v, B_fb u v = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z_b u v)
    {V : ValuationSubring ℂ} (y : CarayolThetaObject X (Spec (CommRingCat.of V)))
    (φ : ResidueField V →+* ℂ)
    (m : CarayolTorusModel (X := X) y)
    (hm_lat_eq : m.uniformisation.lattice = carayolBetaPeriodLattice 𝒪 d P.α Q b f_b z_b)
    (hm_B_heq : HEq m.B B_fb) :
    let ℳ := carayolSelfDualAdelicLat 𝒪 d P.α Q b
    let x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y
    let hbc := carayol_isGroupBaseChange_pullbackMap (X := X) (rfl : New.specMap (φ.comp (residue V)) ≫ y = x)
    ∃ (ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme))
      (η_x : (New.Ô ℚ)ˣ),
      (∀ u q, carayolDiagEmbE D (cmCompositum F d) q * f_b.x.val - u ∈ ℳ →
        ψ_y (QuotientAddGroup.mk u) = m.uniformisation.expMap (carayolBetaPeriodMap f_b z_b q)) ∧
      Function.Injective (hbc.pullSection.toAddMonoidHom.comp ψ_y) ∧
      (∀ (m_t : ℕ), 0 < m_t → ∀ u₁ u₂ : carayolAdelicAlg D (cmCompositum F d), m_t • u₁ ∈ ℳ → m_t • u₂ ∈ ℳ →
        ∀ (Φ Ψ : Module.End ℂ ((x.lineBundle.pow m_t).H0 ℂ)),
          New.Variety.IsTranslationLift (x.lineBundle.pow m_t) (hbc.pullSection (ψ_y (QuotientAddGroup.mk u₁))) Φ →
          New.Variety.IsTranslationLift (x.lineBundle.pow m_t) (hbc.pullSection (ψ_y (QuotientAddGroup.mk u₂))) Ψ →
          ∀ (hl : (x.lineBundle.pow m_t).IsLinearSystem)
            (i : Fin m_t → carayolBaseDualQuot 𝒪 d P.α Q b N₁),
            Φ (Ψ (New.Variety.coordSection hl i)) =
              (carayolAdelicPairing P.α
                (carayolCMInclAdelic D (cmCompositum F d)
                  (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) * u₁)
                ((m_t * N₁) • u₂) : ℂ) • Ψ (Φ (New.Variety.coordSection hl i))) ∧
      CarayolHasSpanningCoords (X := X) x := by
  intro ℳ x hbc
  let φ' : V →+* ℂ := φ.comp (residue V)
  have hpb : New.specMap φ' ≫ y = x := rfl
  choose qApprox hqApprox using fun u : carayolAdelicAlg D (cmCompositum F d) ↦
    exists_carayol_adelic_approx 𝒪 d P.α Q b f_b u
  have h_wellDef (u : carayolAdelicAlg D (cmCompositum F d)) (q : carayolAlg D (cmCompositum F d))
      (hq : carayolDiagEmbE D (cmCompositum F d) q * f_b.x.val - u ∈ ℳ) :
      m.uniformisation.expMap (carayolBetaPeriodMap f_b z_b q) =
        m.uniformisation.expMap (carayolBetaPeriodMap f_b z_b (qApprox u)) := by
    rw [← sub_eq_zero, ← map_sub, ← m.uniformisation.eq_zero_iff, hm_lat_eq]
    have hsub : q - qApprox u ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f_b.x := by
      change carayolDiagEmbE D (cmCompositum F d) (q - qApprox u) * f_b.x.val ∈ ℳ
      have heq : carayolDiagEmbE D (cmCompositum F d) (q - qApprox u) * f_b.x.val =
          (carayolDiagEmbE D (cmCompositum F d) q * f_b.x.val - u) -
            (carayolDiagEmbE D (cmCompositum F d) (qApprox u) * f_b.x.val - u) :=
        carayolAdelicAlg_ext fun w ↦ by simp only [RingHom.map_sub, RingHom.map_mul]; rw [sub_mul]; abel
      rw [heq]; exact ℳ.sub_mem hq (hqApprox u)
    have hmap : carayolBetaPeriodMap f_b z_b q - carayolBetaPeriodMap f_b z_b (qApprox u) =
        carayolBetaPeriodMap f_b z_b (q - qApprox u) := by
      rw [sub_eq_iff_eq_add, ← carayolBetaPeriodMap_add, sub_add_cancel]
    rw [hmap]; exact Submodule.subset_span ⟨q - qApprox u, hsub, rfl⟩
  let ψ_y_raw : carayolAdelicAlg D (cmCompositum F d) →+
      (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) :=
    { toFun := fun u ↦ m.uniformisation.expMap (carayolBetaPeriodMap f_b z_b (qApprox u))
      map_zero' := by
        have h0 : carayolDiagEmbE D (cmCompositum F d) 0 * f_b.x.val - 0 ∈ ℳ := by
          have : carayolDiagEmbE D (cmCompositum F d) 0 * f_b.x.val - 0 = 0 :=
            carayolAdelicAlg_ext fun w ↦ by
              rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_zero, RingHom.map_zero, zero_mul, sub_zero]
          rw [this]; exact ℳ.zero_mem
        rw [← h_wellDef 0 0 h0, carayolBetaPeriodMap_zero, map_zero]
      map_add' := fun u₁ u₂ ↦ by
        have hadd : carayolDiagEmbE D (cmCompositum F d) (qApprox u₁ + qApprox u₂) * f_b.x.val -
            (u₁ + u₂) ∈ ℳ := by
          have heq : carayolDiagEmbE D (cmCompositum F d) (qApprox u₁ + qApprox u₂) * f_b.x.val -
                (u₁ + u₂) =
              (carayolDiagEmbE D (cmCompositum F d) (qApprox u₁) * f_b.x.val - u₁) +
                (carayolDiagEmbE D (cmCompositum F d) (qApprox u₂) * f_b.x.val - u₂) :=
            carayolAdelicAlg_ext fun w ↦ by
              simp only [RingHom.map_sub, RingHom.map_add, RingHom.map_mul]; rw [add_mul]; abel
          rw [heq]; exact ℳ.add_mem (hqApprox u₁) (hqApprox u₂)
        rw [← h_wellDef (u₁ + u₂) (qApprox u₁ + qApprox u₂) hadd, carayolBetaPeriodMap_add, map_add] }
  have hker_le : ℳ ≤ ψ_y_raw.ker := fun u hu ↦ by
    change m.uniformisation.expMap (carayolBetaPeriodMap f_b z_b (qApprox u)) = 0
    have h0 : carayolDiagEmbE D (cmCompositum F d) 0 * f_b.x.val - u ∈ ℳ := by
      have : carayolDiagEmbE D (cmCompositum F d) 0 * f_b.x.val - u = -u :=
        carayolAdelicAlg_ext fun w ↦ by
          rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_neg, RingHom.map_zero, RingHom.map_zero, zero_mul, zero_sub]
      rw [this]; exact ℳ.neg_mem hu
    rw [← h_wellDef u 0 h0, carayolBetaPeriodMap_zero, map_zero]
  let ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
      (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) :=
    QuotientAddGroup.lift ℳ ψ_y_raw hker_le
  have hψ_y_inj : Function.Injective ψ_y := by
    refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ QuotientAddGroup.induction_on q (fun u hu ↦ ?_) hq
    rw [QuotientAddGroup.eq_zero_iff]
    have hlat : carayolBetaPeriodMap f_b z_b (qApprox u) ∈
        carayolBetaPeriodLattice 𝒪 d P.α Q b f_b z_b := by
      rw [← hm_lat_eq, m.uniformisation.eq_zero_iff]; exact hu
    let φ_p : carayolAlg D (cmCompositum F d) →ₗ[ℤ] carayolTangentSpace F :=
      AddMonoidHom.toIntLinearMap ⟨⟨carayolBetaPeriodMap f_b z_b, carayolBetaPeriodMap_zero _ _⟩,
        carayolBetaPeriodMap_add _ _⟩
    have hlat_img : carayolBetaPeriodLattice 𝒪 d P.α Q b f_b z_b =
        (carayolSelfDualFrameLat 𝒪 d P.α Q b f_b.x).map φ_p := by
      calc carayolBetaPeriodLattice 𝒪 d P.α Q b f_b z_b
          = Submodule.span ℤ (φ_p '' (carayolSelfDualFrameLat 𝒪 d P.α Q b f_b.x : Set _)) := rfl
        _ = (Submodule.span ℤ (carayolSelfDualFrameLat 𝒪 d P.α Q b f_b.x : Set _)).map φ_p :=
            (Submodule.map_span φ_p _).symm
        _ = (carayolSelfDualFrameLat 𝒪 d P.α Q b f_b.x).map φ_p := by rw [Submodule.span_eq]
    rw [hlat_img] at hlat
    obtain ⟨r, hr, hr_eq⟩ := Submodule.mem_map.mp hlat
    have hmem : carayolDiagEmbE D (cmCompositum F d) (qApprox u) * f_b.x.val ∈ ℳ :=
      (carayolBetaPeriodMap_injective hindef d f_b z_b hr_eq) ▸ hr
    have hu_eq : (carayolDiagEmbE D (cmCompositum F d) (qApprox u) * f_b.x.val) -
        (carayolDiagEmbE D (cmCompositum F d) (qApprox u) * f_b.x.val - u) = u :=
      carayolAdelicAlg_ext fun w ↦ by rw [RingHom.map_sub, RingHom.map_sub, sub_sub_cancel]
    exact hu_eq ▸ ℳ.sub_mem hmem (hqApprox u)
  have hkill_of (k : ℕ) (u : carayolAdelicAlg D (cmCompositum F d)) (hu : k • u ∈ ℳ) :
      k • ψ_y (QuotientAddGroup.mk u) = 0 := by
    change k • ψ_y_raw u = 0
    rw [← map_nsmul ψ_y_raw k u]
    exact hker_le hu
  have hψ_x_inj : Function.Injective (hbc.pullSection.toAddMonoidHom.comp ψ_y) := by
    refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ hψ_y_inj ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ℳ q
    obtain ⟨m₀, hm₀, hmu'⟩ := carayol_exists_nsmul_mem_selfDual 𝒪 d P.α Q b u
    have hm_unit : IsUnit (m₀ : V) :=
      IsUnit.of_map φ' _ (by rw [map_natCast]; exact (Nat.cast_ne_zero.mpr hm₀).isUnit)
    exact (carayol_eq_zero_of_tors_pullSection (X := X) hpb hm_unit (hkill_of m₀ u hmu') hq).trans
      ψ_y.map_zero.symm
  obtain ⟨ε_φ, hε_φ⟩ := carayol_exists_unit_on_roots_of_unity (E := cmCompositum F d) φ'
  obtain ⟨_, ε_b, hframe_b⟩ := f_b.isFrame
  let η_x : (New.Ô ℚ)ˣ := ε_φ * ε_b
  have hx_eq : New.specMap φ ≫ New.specMap (residue V) ≫ y = x := by
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  have h_span : CarayolHasSpanningCoords (X := X) x := hx_eq ▸
    carayol_hasSpanningCoords_comp_ring (X := X) φ (carayol_hasSpanningCoords_of_torusModel m)
  refine ⟨ψ_y, η_x, fun u q hq ↦ (h_wellDef u q hq).symm, hψ_x_inj, ?_, h_span⟩
  intro m_t _ u₁ u₂ hu₁ hu₂ Φ Ψ hΦ hΨ hl i
  let ε_b_ad := carayolCMInclAdelic D (cmCompositum F d)
    (New.finAdeleIncl ℚ (cmCompositum F d) (ε_b.val : New.𝔸f ℚ))
  let t_ad : New.𝔸f (cmCompositum F d) := quatTrd ((ε_b_ad * u₁) *
    carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
    carayolStarAdelic ((m_t * N₁) • u₂) * carayolDiagEmbE D (cmCompositum F d) P.α.val)
  obtain ⟨c_V, hc_alg, hc_φ⟩ := hε_φ t_ad
  have hphase_eq : algebraMap V ℂ c_V =
      (m_t • m.B).riemannPhase (carayolBetaPeriodMap f_b z_b (qApprox u₁))
        (carayolBetaPeriodMap f_b z_b (qApprox u₂)) := by
    rw [hc_alg]
    have h0 := carayol_riemannPhase_nsmul_heq hm_lat_eq hm_B_heq m_t
      (carayolBetaPeriodMap f_b z_b (qApprox u₁)) (carayolBetaPeriodMap f_b z_b (qApprox u₂))
    have h1 := carayolBetaForm_riemannPhase_eq_adelicPairing hindef 𝒪 d P hpos₀ hpos_ram f_b
      z_b B_fb hB_fb ε_b hframe_b.symm m_t (qApprox u₁) (qApprox u₂)
    have h2 := carayolAdelicPairing_eq_of_sub_mem hN₁ (ε := ε_b) hu₁ hu₂ (hqApprox u₁) (hqApprox u₂)
    exact (h0.trans (h1.trans (congrArg ((↑) : Circle → ℂ) h2))).symm
  have hφc_eq : φ' c_V =
      (carayolAdelicPairing P.α
        (carayolCMInclAdelic D (cmCompositum F d)
          (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) * u₁)
        ((m_t * N₁) • u₂) : ℂ) := by
    rw [hc_φ]; refine congrArg ((↑) : Circle → ℂ) ?_
    change New.ψf (cmCompositum F d) (t_ad * New.finAdeleIncl ℚ (cmCompositum F d) (ε_φ.val : New.𝔸f ℚ)) =
      New.ψf (cmCompositum F d) (quatTrd _)
    refine congrArg (New.ψf (cmCompositum F d)) ?_
    have htr (c : New.𝔸f (cmCompositum F d)) (w : carayolAdelicAlg D (cmCompositum F d)) :
        quatTrd (carayolCMInclAdelic D (cmCompositum F d) c * w) = c * quatTrd w := by
      rcases w with ⟨_, _, _, _⟩; simp [quatTrd, carayolCMInclAdelic]; ring
    have hmul_c : carayolCMInclAdelic D (cmCompositum F d)
            (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) * u₁ *
          carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolStarAdelic ((m_t * N₁) • u₂) * carayolDiagEmbE D (cmCompositum F d) P.α.val =
        carayolCMInclAdelic D (cmCompositum F d)
            (New.finAdeleIncl ℚ (cmCompositum F d) (ε_φ.val : New.𝔸f ℚ)) *
          ((ε_b_ad * u₁) * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
            carayolStarAdelic ((m_t * N₁) • u₂) * carayolDiagEmbE D (cmCompositum F d) P.α.val) :=
      carayolAdelicAlg_ext fun w ↦ by
        have hη : carayolCMInclAdelic D (cmCompositum F d)
              (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) =
            carayolCMInclAdelic D (cmCompositum F d)
              (New.finAdeleIncl ℚ (cmCompositum F d) (ε_φ.val : New.𝔸f ℚ)) * ε_b_ad := by
          simp only [η_x, ε_b_ad, Units.val_mul]
          rw [Subring.coe_mul, RingHom.map_mul, RingHom.map_mul]
        rw [hη]; simp only [RingHom.map_mul]; simp only [mul_assoc]
    rw [hmul_c, htr, mul_comm]
  rw [← hφc_eq]
  exact carayol_commutator_transport (X := X) φ' hpb m (hkill_of m_t u₁ hu₁) (hkill_of m_t u₂ hu₂)
    hphase_eq hΦ hΨ hl i

end OpaqueTorsionMap

end Lib.HilbertGalois.Carayol
