module

public import Lib.HilbertGalois.BaseChange.QuatFiniteDim
public import Lib.HilbertGalois.BaseChange.QuatTraceExpansion
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatching
import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
import Lib.HilbertGalois.BaseChange.QuatOrbitalStab
import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOp
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Compactness.Compact

/-!
# Definite orbital-sum trace expansion & local-to-global trace comparison

Combines `New.trace_eq_weighted_sum`, `QuatFiniteDim`, `QuatTraceExpansion`, `QuatGlobalNormMatching`,
and the split/unramified local matching theorems to deduce the exact `η`-averaged global trace
identity from local orbital matching at `v` and `S.Ram_aux` (`v_{q₀}(det) = 1` odd kills all
central/singular classes with zero Shalika germs even at `p = ℓ = 2`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section OrbitalTraceFactorization

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

private lemma quatCentralTestFn_finset_sum {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → MonoidAlgebra ℂ D.QuatAdelic)
    (g : D.QuatAdelic) :
    quatCentralTestFn D K χ (∑ j ∈ s, c j • a j) g =
      ∑ j ∈ s, c j * quatCentralTestFn D K χ (a j) g := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← zero_smul ℂ (0 : MonoidAlgebra ℂ D.QuatAdelic), quatCentralTestFn_smul, zero_mul]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, quatCentralTestFn_add, quatCentralTestFn_smul, ih]

private lemma finsum_sum_of_finite_support {α ι : Type*} (s : Finset ι) (f : ι → α → ℂ)
    (hfin : ∀ j ∈ s, (Function.support (f j)).Finite) :
    ∑ᶠ x : α, (∑ j ∈ s, f j x) = ∑ j ∈ s, ∑ᶠ x : α, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfin_s : (Function.support fun x ↦ ∑ j ∈ s, f j x).Finite := by
      refine (s.finite_toSet.biUnion fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj)).subset
        fun x hx ↦ ?_
      by_contra hnot
      apply hx
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_contra hj0
      exact hnot (Set.mem_biUnion hj hj0)
    simp only [Finset.sum_insert ha]
    rw [finsum_add_distrib (hfin a (Finset.mem_insert_self a s)) hfin_s,
      ih (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj))]

private lemma finsum_mul_const_of_finite_support {α : Type*} (c : ℂ) (f : α → ℂ)
    (hfin : (Function.support f).Finite) :
    ∑ᶠ x : α, c * f x = c * ∑ᶠ x : α, f x := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
      (fun x hx ↦ hfin.mem_toFinset.mpr fun h0 ↦ hx (by simp [h0])),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun x hx ↦ hfin.mem_toFinset.mpr hx),
    Finset.mul_sum]

private lemma finite_support_quatCentralTestFn_class {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (a : MonoidAlgebra ℂ D.QuatAdelic) (r₁ r₂ : D.QuatAdelic) :
    {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      quatCentralTestFn D K χ a (r₁⁻¹ * D.diagEmb q.out * r₂) ≠ 0}.Finite := by
  classical
  have hsub : {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      quatCentralTestFn D K χ a (r₁⁻¹ * D.diagEmb q.out * r₂) ≠ 0} ⊆
      ⋃ g ∈ a.coeff.support, {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
        r₁⁻¹ * D.diagEmb q.out * r₂ ∈
          (D.scalarAdelic.range : Set D.QuatAdelic) * {g} * (K : Set D.QuatAdelic)} := by
    intro q hq
    have hex_q' : ∃ q' : D.QuatAdelic ⧸ K,
        New.Variety.cosetFn K a q' *
          (if h : ∃ z : (New.𝔸f F)ˣ,
              (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ * (r₁⁻¹ * D.diagEmb q.out * r₂)) :
                D.QuatAdelic ⧸ K) = q'
          then (χ h.choose : ℂ)⁻¹ else 0) ≠ 0 := by
      by_contra hn; push Not at hn; exact hq (by simp [quatCentralTestFn, hn])
    obtain ⟨q', hq'⟩ := hex_q'
    have hcos : New.Variety.cosetFn K a q' ≠ 0 := fun h0 ↦ hq' (by simp [h0])
    have hex : ∃ z : (New.𝔸f F)ˣ,
        (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ * (r₁⁻¹ * D.diagEmb q.out * r₂)) :
          D.QuatAdelic ⧸ K) = q' := by
      by_contra hn; exact hq' (by simp [hn])
    have hcos_eq : New.Variety.cosetFn K a q' =
        ∑ g ∈ a.coeff.support, if (g : D.QuatAdelic ⧸ K) = q' then a.coeff g else 0 := by
      simp [New.Variety.cosetFn, New.Variety.asAlgebraHom_eq_sum_support, Finsupp.single_apply]
    rw [hcos_eq] at hcos
    have hex_g : ∃ g ∈ a.coeff.support,
        (if (g : D.QuatAdelic ⧸ K) = q' then a.coeff g else 0) ≠ 0 := by
      by_contra hn; push Not at hn; exact hcos (Finset.sum_eq_zero hn)
    obtain ⟨g, hg, hgq'⟩ := hex_g
    have hmk : (g : D.QuatAdelic ⧸ K) = q' := by
      by_contra hne; simp [hne] at hgq'
    obtain ⟨z, hz⟩ := hex
    have hk : g⁻¹ * ((D.scalarAdelic z)⁻¹ * (r₁⁻¹ * D.diagEmb q.out * r₂)) ∈ K :=
      QuotientGroup.eq.mp (hmk.trans hz.symm)
    refine Set.mem_biUnion hg ⟨D.scalarAdelic z * g, ⟨D.scalarAdelic z, ⟨z, rfl⟩, g, rfl, rfl⟩,
      g⁻¹ * ((D.scalarAdelic z)⁻¹ * (r₁⁻¹ * D.diagEmb q.out * r₂)), hk, by group⟩
  exact (a.coeff.support.finite_toSet.biUnion fun g _ ↦
    finite_class_coset_mod_center D hD 𝒪 K hK_le r₁ r₂ g).subset hsub

private lemma classSum_expand {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (τ : D.QuatAdelic ≃* D.QuatAdelic) (k : ℕ)
    (s : Module.End ℂ (QuatWeightSpace F (QuatWeight.parallel k)))
    {m : ℕ} (c : Fin m → ℂ) (a : Fin m → MonoidAlgebra ℂ D.QuatAdelic)
    (hQ_fin : Finite (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup D.QuatAdelic) : Set D.QuatAdelic))) :
    let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    let Q := DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)
    ∑ᶠ cl : Q, ((quatCenterSubgroup D).relIndex
        ((ConjAct.toConjAct cl.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
      ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
        quatCentralTestFn D K χ (∑ j : Fin m, c j • a j)
          (cl.out⁻¹ * D.diagEmb q.out * τ cl.out) *
        LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
          (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) =
    ∑ j : Fin m, c j *
      ∑ᶠ cl : Q, ((quatCenterSubgroup D).relIndex
          ((ConjAct.toConjAct cl.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
        ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
          quatCentralTestFn D K χ (a j) (cl.out⁻¹ * D.diagEmb q.out * τ cl.out) *
          LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
            (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) := by
  intro ZK Q
  have hfin_q (cl : Q) (j : Fin m) :
      (Function.support fun q : D.Carrierˣ ⧸ quatCenterSubgroup D ↦
        quatCentralTestFn D K χ (a j) (cl.out⁻¹ * D.diagEmb q.out * τ cl.out) *
        LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
          (s.comp (D.weightRep (QuatWeight.parallel k) q.out))).Finite :=
    (finite_support_quatCentralTestFn_class D hD 𝒪 K hK_le χ (a j)
      cl.out (τ cl.out)).subset fun q hq h0 ↦ hq (by simp [h0])
  have hfin_q_c (cl : Q) (j : Fin m) :
      (Function.support fun q : D.Carrierˣ ⧸ quatCenterSubgroup D ↦
        c j * (quatCentralTestFn D K χ (a j) (cl.out⁻¹ * D.diagEmb q.out * τ cl.out) *
        LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
          (s.comp (D.weightRep (QuatWeight.parallel k) q.out)))).Finite :=
    (hfin_q cl j).subset fun q hq h0 ↦ hq (by simp [h0])
  have hmul_c (x y z : ℂ) : (x * y) * z = x * (y * z) := mul_assoc x y z
  have hinner (cl : Q) :
      ((quatCenterSubgroup D).relIndex ((ConjAct.toConjAct cl.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
        ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
          quatCentralTestFn D K χ (∑ j : Fin m, c j • a j)
            (cl.out⁻¹ * D.diagEmb q.out * τ cl.out) *
          LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
            (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) =
      ∑ j : Fin m, c j * (((quatCenterSubgroup D).relIndex
          ((ConjAct.toConjAct cl.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
        ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
          quatCentralTestFn D K χ (a j) (cl.out⁻¹ * D.diagEmb q.out * τ cl.out) *
          LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
            (s.comp (D.weightRep (QuatWeight.parallel k) q.out))) := by
    simp_rw [quatCentralTestFn_finset_sum, Finset.sum_mul, hmul_c (c _)]
    rw [finsum_sum_of_finite_support _ _ (fun j _ ↦ hfin_q_c cl j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finsum_mul_const_of_finite_support _ _ (hfin_q cl j), mul_left_comm]
  simp_rw [hinner]
  rw [finsum_sum_of_finite_support _ _ (fun _ _ ↦ Set.toFinite _)]
  refine Finset.sum_congr rfl fun j _ ↦ finsum_mul_const_of_finite_support _ _ (Set.toFinite _)

private lemma global_trace_eq_of_local_orbital_matching_core {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    (hk3 : 3 ≤ k) {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (C_v : ℂ) (C_aux : New.FinPlace F → ℂ)
    (op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)))
    (op_L : Module.End ℂ
      (DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L)))))
    (H_F : Module.End ℂ (DefiniteQuatFn Q.D (QuatWeight.parallel k)))
    (H_L : Module.End ℂ (DefiniteQuatFn (baseChangeQuat Q.D L) (QuatWeight.parallel k)))
    (hop_F : ∀ (i : Fin p) (f : DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)),
      (op_F i f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) = H_F f.1)
    (hop_L : ∀ f : DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L
        (Q.ω.comp (Units.map (New.adeleNorm F L))),
      (op_L f : DefiniteQuatFn (baseChangeQuat Q.D L) (QuatWeight.parallel k)) =
        (galoisIntertwiner Q.D σ k ∘ₗ H_L) f.1)
    {m : ℕ} (c : Fin m → ℂ)
    (a_F : Fin m → MonoidAlgebra ℂ Q.D.QuatAdelic)
    (a_L : Fin m → MonoidAlgebra ℂ (baseChangeQuat Q.D L).QuatAdelic)
    (haF_act : ∀ f : DefiniteQuatFn Q.D (QuatWeight.parallel k),
      (∀ u ∈ S.K'_F, ∀ g, f (g * u) = f g) →
      H_F f = (New.rightRegular ℂ Q.D.QuatAdelic _).asAlgebraHom (∑ j : Fin m, c j • a_F j) f)
    (haL_act : ∀ f : DefiniteQuatFn (baseChangeQuat Q.D L) (QuatWeight.parallel k),
      (∀ u ∈ S.K_L, ∀ g, f (g * u) = f g) →
      H_L f = (New.rightRegular ℂ (baseChangeQuat Q.D L).QuatAdelic _).asAlgebraHom
        (∑ j : Fin m, c j • a_L j) f)
    (hsingle : ∀ j : Fin m,
      let D_L := baseChangeQuat Q.D L
      let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
      let ZK_L : Subgroup D_L.QuatAdelic := D_L.scalarAdelic.range ⊔ S.K_L
      let ZK_F : Subgroup Q.D.QuatAdelic := Q.D.scalarAdelic.range ⊔ S.K'_F
      let QL := DoubleCoset.Quotient (D_L.diagEmb.range : Set D_L.QuatAdelic)
        (ZK_L : Set D_L.QuatAdelic)
      let QF := DoubleCoset.Quotient (Q.D.diagEmb.range : Set Q.D.QuatAdelic)
        (ZK_F : Set Q.D.QuatAdelic)
      (∑ᶠ cl : QL, ((quatCenterSubgroup D_L).relIndex
          ((ConjAct.toConjAct cl.out • ZK_L).comap D_L.diagEmb) : ℂ)⁻¹ *
          ∑ᶠ q : D_L.Carrierˣ ⧸ quatCenterSubgroup D_L,
            quatCentralTestFn D_L S.K_L ω_L (a_L j)
              (cl.out⁻¹ * D_L.diagEmb q.out * galoisAdelic Q.D σ cl.out) *
            LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
              ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) q.out))) =
      ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) * ∑ i : Fin p,
        ∑ᶠ cl : QF, ((quatCenterSubgroup Q.D).relIndex
            ((ConjAct.toConjAct cl.out • ZK_F).comap Q.D.diagEmb) : ℂ)⁻¹ *
            ∑ᶠ q : Q.D.Carrierˣ ⧸ quatCenterSubgroup Q.D,
              quatCentralTestFn Q.D S.K'_F (Q.ω * S.η ^ i.1) (a_F j)
                (cl.out⁻¹ * Q.D.diagEmb q.out * cl.out) *
              LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
                (Q.D.weightRep (QuatWeight.parallel k) q.out)) :
    LinearMap.trace ℂ
      (DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L)))) op_L =
    ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) *
      ∑ i : Fin p, LinearMap.trace ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) (op_F i) := by
  classical
  have _ := hk3
  let D_L := baseChangeQuat Q.D L
  let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
  have hD_L : D_L.IsDefiniteQuat := isDefiniteQuat_baseChange Q.D Q.D_def
  obtain ⟨hQL_fin, _⟩ :=
    definite_quat_finiteDimensional D_L hD_L S.𝒪_L S.K_L S.K_L_open S.K_L_le k ω_L
  obtain ⟨hQF_fin, _⟩ :=
    definite_quat_finiteDimensional Q.D Q.D_def Q.𝒪 S.K'_F S.K'_F_open (S.K'_F_le.trans Q.K_le) k Q.ω
  have hσ_pow : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
  obtain ⟨op_L', hop_L', htr_L_comm⟩ :=
    trace_comp_galoisIntertwiner_comm Q.D hp.pos σ hσ_pow k S.K_L S.K_L_open S.K_L_gal Q.ω op_L H_L hop_L
  have hω_L_prin (a : Lˣ) :
      (ω_L (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : L) : ℂ) ^ (k - 2) := by
    have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
    have hnorm_id : Units.map (New.adeleNorm F L) (New.principalIdele a) =
        New.principalIdele (Units.map (Algebra.norm F) a) := by
      apply Units.ext
      apply New.adeleMap_injective (algebraMap F L)
      change New.finAdeleIncl F L (New.adeleNorm F L (algebraMap L (New.𝔸f L) (a : L))) =
        New.finAdeleIncl F L (algebraMap F (New.𝔸f F) (Algebra.norm F (a : L)))
      rw [New.finAdeleIncl_adeleNorm]
      simp_rw [New.adeleMap_algebraMap]
      rw [← map_prod (algebraMap L (New.𝔸f L))]
      change algebraMap L (New.𝔸f L) (∏ τ : L ≃ₐ[F] L, τ (a : L)) = _
      rw [← Algebra.norm_eq_prod_automorphisms F (a : L)]
    change (Q.ω (Units.map (New.adeleNorm F L) (New.principalIdele a)) : ℂ) = _
    rw [hnorm_id, Q.ω_principal, Units.coe_map, Algebra.norm_norm]
  have hsymm_eq : σ.symm = σ ^ (p - 1) := by
    apply mul_left_cancel (a := σ)
    rw [show σ * σ.symm = 1 from AlgEquiv.ext fun y ↦ σ.apply_symm_apply y,
      ← pow_succ', Nat.sub_add_cancel hp.pos, hσ_pow]
  have hK_pow (n : ℕ) : ∀ g ∈ S.K_L, galoisAdelic Q.D (σ ^ n) g ∈ S.K_L := by
    induction n with
    | zero =>
      intro g hg
      have h1 : galoisAdelic Q.D (σ ^ 0) g = g := by
        apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> exact New.adeleMap_id _
      rwa [h1]
    | succ n ih =>
      intro g hg
      have hcomp : galoisAdelic Q.D (σ ^ (n + 1)) g = galoisAdelic Q.D σ (galoisAdelic Q.D (σ ^ n) g) := by
        apply Units.ext; ext <;> simp [galoisAdelic, pow_succ', New.adeleMap_adeleMap] <;> rfl
      rw [hcomp]; exact S.K_L_gal _ (ih g hg)
  have hτ_K_inv : ∀ g ∈ S.K_L, (galoisAdelic Q.D σ).symm g ∈ S.K_L := fun g hg ↦ by
    change galoisAdelic Q.D σ.symm g ∈ S.K_L
    rw [hsymm_eq]; exact hK_pow (p - 1) g hg
  have hτ_D_bij : Function.Bijective (galoisCarrier Q.D σ) :=
    ⟨fun a b hab ↦ by
      have h1 := congrArg (galoisCarrier Q.D σ.symm) hab
      simpa [galoisCarrier, Units.ext_iff, QuaternionAlgebra.ext_iff] using h1,
    fun b ↦ ⟨galoisCarrier Q.D σ.symm b, by apply Units.ext; ext <;> simp [galoisCarrier]⟩⟩
  have hτ_diag (γ : D_L.Carrierˣ) :
      galoisAdelic Q.D σ (D_L.diagEmb γ) = D_L.diagEmb (galoisCarrier Q.D σ γ) := by
    apply Units.ext; ext <;> simp [galoisAdelic, QuatAlg.diagEmb, quatMap, galoisCarrier]
  have hτ_scalar (z : (New.𝔸f L)ˣ) : ∃ z' : (New.𝔸f L)ˣ,
      galoisAdelic Q.D σ (D_L.scalarAdelic z) = D_L.scalarAdelic z' ∧ ω_L z' = ω_L z := by
    let z' : (New.𝔸f L)ˣ := Units.map (New.adeleMap (σ : L →+* L)).toMonoidHom z
    refine ⟨z', ?_, ?_⟩
    · apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [galoisAdelic, QuatAlg.scalarAdelic, z']
    · have hnorm : Units.map (New.adeleNorm F L) z' = Units.map (New.adeleNorm F L) z := by
        apply Units.ext
        exact New.denseRange_algebraMap_finAdele.eq
          (f := fun y : New.𝔸f L ↦ New.adeleNorm F L (New.adeleMap (σ : L →+* L) y))
          (g := New.adeleNorm F L)
          (fun a : L ↦ by simp [Algebra.norm_eq_of_algEquiv σ])
          ((New.continuous_adeleNorm F L).comp (New.continuous_adeleMap _))
          (New.continuous_adeleNorm F L) z.val
      simp only [ω_L, MonoidHom.comp_apply, hnorm]
  have hT_L (f : DefiniteQuatFormsChar D_L k S.K_L ω_L) :
      (op_L' f : DefiniteQuatFn D_L (QuatWeight.parallel k)) =
        (New.rightRegular ℂ D_L.QuatAdelic _).asAlgebraHom (∑ j : Fin m, c j • a_L j)
          (fun g ↦ galoisWeightMap σ k (f.1 ((galoisAdelic Q.D σ).symm g))) := by
    have hmem := galoisIntertwiner_mem_formsChar Q.D hp.pos σ hσ_pow k S.K_L S.K_L_open S.K_L_gal Q.ω f.2
    rw [hop_L' f]
    exact haL_act _ fun u hu g ↦ hmem.1.2.2 u hu g
  have htr_L := trace_definiteQuatFormsChar_eq_classSum D_L hD_L S.𝒪_L S.K_L S.K_L_open S.K_L_le k
    ω_L hω_L_prin (omega_L_triv_on_K_L S hp hdeg hσ_ord hS_split) (galoisAdelic Q.D σ) S.K_L_gal
    hτ_K_inv (galoisCarrier Q.D σ) hτ_D_bij hτ_diag hτ_scalar (galoisWeightMap σ k)
    (galoisWeightMap_comp_weightRep Q.D σ k) (∑ j : Fin m, c j • a_L j) op_L' hT_L
  have hχ_F_prin (i : Fin p) (a : Fˣ) :
      ((Q.ω * S.η ^ i.1) (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2) := by
    simp [S.η_principal a, Q.ω_principal a]
  have hT_F (i : Fin p) (f : DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) :
      (op_F i f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) =
        (New.rightRegular ℂ Q.D.QuatAdelic _).asAlgebraHom (∑ j : Fin m, c j • a_F j)
          (fun g ↦ (LinearMap.id : Module.End ℂ _) (f.1 ((MulEquiv.refl Q.D.QuatAdelic).symm g))) :=
    (hop_F i f).trans (haF_act _ fun u hu g ↦ f.2.1.2.2 u hu g)
  have htr_F (i : Fin p) := trace_definiteQuatFormsChar_eq_classSum Q.D Q.D_def Q.𝒪 S.K'_F
    S.K'_F_open (S.K'_F_le.trans Q.K_le) k (Q.ω * S.η ^ i.1) (hχ_F_prin i)
    (omega_eta_triv_on_K'_F S hp hdeg hσ_ord hS_split i) (MulEquiv.refl _) (fun _ h ↦ h)
    (fun _ h ↦ h) (MonoidHom.id _) Function.bijective_id (fun _ ↦ rfl) (fun z ↦ ⟨z, rfl, rfl⟩)
    LinearMap.id (fun _ ↦ rfl) (∑ j : Fin m, c j • a_F j) (op_F i) (hT_F i)
  have hL_expand := (htr_L_comm.trans htr_L).trans
    (classSum_expand D_L hD_L S.𝒪_L S.K_L S.K_L_le ω_L (galoisAdelic Q.D σ) k
      (galoisWeightMap σ k) c a_L hQL_fin)
  have hF_expand (i : Fin p) := (htr_F i).trans
    (classSum_expand Q.D Q.D_def Q.𝒪 S.K'_F (S.K'_F_le.trans Q.K_le) (Q.ω * S.η ^ i.1)
      (MulEquiv.refl _) k LinearMap.id c a_F hQF_fin)
  rw [hL_expand]
  simp_rw [hF_expand, MulEquiv.refl_apply, LinearMap.id_comp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  exact hsingle j

/-- **Global trace identity from local orbital matching at `v` and `Ram_aux`**: valid for ALL
primes `p` (including `p = 2`), equating `Tr(op_L | V_L(ω_L))` with
`((C_v * ∏ C_aux) / p) * ∑_{i : Fin p} Tr(op_F i | V_F(ω * η^i))`. -/
theorem global_trace_eq_of_local_orbital_matching {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (w_q₀ : New.FinPlace L) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_SL : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (hw_q₀ : w_q₀.below F = q₀) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧ (w_pick u).q = u.q ∧
      w_pick u ∉ S.S_L ∧ ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (e : New.FinPlace F → ℕ) (C_v : ℂ) (C_aux : New.FinPlace F → ℂ)
    (hC_v : ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v))
      (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v),
      IsLocalNormAt hw_v (New.locMap σ.toRingHom hw_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ) (locK1 w_v S.r_w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele v)).comp (localNormAt hw_v))
          (locK1 w_v S.r_w) (TauCeti.diagGL ![S.x_L ^ M, 1])) δ =
      C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc v)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele v)) (S.K'_F_loc v)
          (TauCeti.diagGL ![x ^ M, 1])) γ)
    (hC_aux : ∀ u ∈ S.Ram_aux, ∀ (hwu : (S.w_aux u).below F = u)
      (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
      (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
      IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
          (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1])) δ =
      C_aux u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])) γ)
    (op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)))
    (op_L : Module.End ℂ
      (DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L)))))
    (hop_F : ∀ (i : Fin p) (f : DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)),
      (op_F i f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) =
        (quatHeckeT Q.D q₀ (Q.φ q₀) S.K'_F ∘ₗ (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦ quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
          (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod) f.1)
    (hop_L : ∀ f : DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L))),
      (op_L f : DefiniteQuatFn (baseChangeQuat Q.D L) (QuatWeight.parallel k)) =
        (galoisIntertwiner Q.D σ k ∘ₗ
          quatHeckeT (baseChangeQuat Q.D L) w_q₀ (baseChangeFinSplit Q.D rfl (Q.φ (w_q₀.below F))) S.K_L ∘ₗ
          (quatHeckeU (baseChangeQuat Q.D L) w_v (baseChangeFinSplit Q.D rfl (Q.φ (w_v.below F))) S.K_L ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦ quatHeckeU (baseChangeQuat Q.D L) (S.w_aux u)
            (baseChangeFinSplit Q.D rfl (Q.φ ((S.w_aux u).below F))) S.K_L ^ M_aux u).prod ∘ₗ
          (T.map fun u ↦ quatHeckeT (baseChangeQuat Q.D L) (w_pick u)
            (baseChangeFinSplit Q.D rfl (Q.φ ((w_pick u).below F))) S.K_L ^ e u).prod) f.1) :
    LinearMap.trace ℂ
      (DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L)))) op_L =
    ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) *
      ∑ i : Fin p, LinearMap.trace ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) (op_F i) := by
  classical
  let D_L := baseChangeQuat Q.D L
  let φ_L := fun w : New.FinPlace L ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
  let H_F : Module.End ℂ (DefiniteQuatFn Q.D (QuatWeight.parallel k)) :=
    quatHeckeT Q.D q₀ (Q.φ q₀) S.K'_F ∘ₗ
      (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦ quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod
  let H_L : Module.End ℂ (DefiniteQuatFn D_L (QuatWeight.parallel k)) :=
    quatHeckeT D_L w_q₀ (φ_L w_q₀) S.K_L ∘ₗ
      (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod
  obtain ⟨m, c, g_T, a_F, a_L, haF_coset, haL_coset, haF_act, haL_act⟩ :=
    exists_monoidAlgebra_of_composite_hecke hp hdeg hσ_ord hw_v_q hx S q₀ w_q₀ hq₀_S hq₀_SL
      hq₀_split hw_q₀ M hM M_aux hM_aux T w_pick hT e
  exact global_trace_eq_of_local_orbital_matching_core hk3 Q hp hdeg σ hσ_ord hS_split S C_v C_aux
    op_F op_L H_F H_L hop_F hop_L c a_F a_L (fun _ h ↦ haF_act h) (fun _ h ↦ haL_act h) fun j ↦
    single_doubleCoset_classSum_eq Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq x hx hS_split S
      q₀ w_q₀ hq₀_S hq₀_SL hq₀_split hw_q₀ M hM M_aux hM_aux T w_pick hT C_v C_aux hC_v hC_aux
      (g_T j) (a_F j) (a_L j) (haF_coset j) (haL_coset j)

/-- **Global `U_{v₀}^{M_{v₀}}`-regularized trace identity from local orbital matching at `v` and `Ram_aux`**. -/
theorem v0_global_trace_eq_of_local_orbital_matching {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_v0 : ∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (e : New.FinPlace F → ℕ) (C_v : ℂ) (C_aux : New.FinPlace F → ℂ)
    (hC_v : ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v))
      (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v),
      IsLocalNormAt hw_v (New.locMap σ.toRingHom hw_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ) (locK1 w_v S.r_w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele v)).comp (localNormAt hw_v))
          (locK1 w_v S.r_w) (TauCeti.diagGL ![S.x_L ^ M, 1])) δ =
      C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc v)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele v)) (S.K'_F_loc v)
          (TauCeti.diagGL ![x ^ M, 1])) γ)
    (hC_aux : ∀ u ∈ S.Ram_aux, ∀ (hwu : (S.w_aux u).below F = u)
      (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
      (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
      IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
          (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1])) δ =
      C_aux u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])) γ)
    (op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)))
    (op_L : Module.End ℂ
      (DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L)))))
    (hop_F : ∀ (i : Fin p) (f : DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)),
      (op_F i f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) =
        ((quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ∘ₗ
          (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦ quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
          (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod) f.1)
    (hop_L : ∀ f : DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L))),
      (op_L f : DefiniteQuatFn (baseChangeQuat Q.D L) (QuatWeight.parallel k)) =
        (galoisIntertwiner Q.D σ k ∘ₗ
          (quatHeckeU (baseChangeQuat Q.D L) w₁₀ (baseChangeFinSplit Q.D rfl (Q.φ (w₁₀.below F))) S.K_L ^ M_v0) ∘ₗ
          (quatHeckeU (baseChangeQuat Q.D L) w_v (baseChangeFinSplit Q.D rfl (Q.φ (w_v.below F))) S.K_L ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦ quatHeckeU (baseChangeQuat Q.D L) (S.w_aux u)
            (baseChangeFinSplit Q.D rfl (Q.φ ((S.w_aux u).below F))) S.K_L ^ M_aux u).prod ∘ₗ
          (T.map fun u ↦ quatHeckeT (baseChangeQuat Q.D L) (w_pick u)
            (baseChangeFinSplit Q.D rfl (Q.φ ((w_pick u).below F))) S.K_L ^ e u).prod) f.1) :
    LinearMap.trace ℂ
      (DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L (Q.ω.comp (Units.map (New.adeleNorm F L)))) op_L =
    ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) *
      ∑ i : Fin p, LinearMap.trace ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) (op_F i) := by
  classical
  let D_L := baseChangeQuat Q.D L
  let φ_L := fun w : New.FinPlace L ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
  let H_F : Module.End ℂ (DefiniteQuatFn Q.D (QuatWeight.parallel k)) :=
    (quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ∘ₗ
      (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦ quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod
  let H_L : Module.End ℂ (DefiniteQuatFn D_L (QuatWeight.parallel k)) :=
    (quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0) ∘ₗ
      (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod
  obtain ⟨m, c, g_T, a_F, a_L, haF_act, haL_act, haF_coset, haL_coset⟩ :=
    exists_monoidAlgebra_of_composite_hecke_v0 hp hdeg hσ_ord hw_v_q hx S v₀ hv₀_S hv₀_ne
      r_v0 hr_v0 hKF_v0 w₁₀ hw₁₀ hw₁₀_split (hKL_v0 w₁₀ hw₁₀) M_v0 hM_v0 M hM M_aux hM_aux T w_pick hT e
  refine global_trace_eq_of_local_orbital_matching_core hk3 Q hp hdeg σ hσ_ord hS_split S C_v C_aux
    op_F op_L H_F H_L hop_F hop_L c a_F a_L
    (fun f hf ↦ by
      rw [haF_act f hf]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply])
    (fun f hf ↦ by
      rw [haL_act f hf]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply])
    fun j ↦ v0_single_doubleCoset_classSum_eq Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq x hx hS_split S
      v₀ hv₀_S hv₀_ne r_v0 hr_v0 hKF_v0 w₁₀ hw₁₀ hw₁₀_split hKL_v0 M_v0 hM_v0 M hM M_aux hM_aux
      T w_pick hT C_v C_aux hC_v hC_aux (g_T j) (a_F j) (a_L j) (haF_coset j) (haL_coset j)

end OrbitalTraceFactorization

end Lib.HilbertGalois.BaseChange
