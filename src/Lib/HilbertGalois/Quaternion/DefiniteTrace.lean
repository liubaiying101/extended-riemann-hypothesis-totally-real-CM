module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite orbital trace formula on definite quaternionic modular forms

Round-2 skeleton split from `DefiniteHecke.lean`:
* `trace_quatConvOp_eq_orbitalSum`: trace of `quatConvLin` on `DefiniteQuatForms D (parallel k) K`
  as an explicit finite orbital sum of `quatOrbitalTerm` over `ConjClasses (Dˣ(F) / Fˣ)`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private instance instContinuousMulQuat {T : Type*} [CommRing T] [TopologicalSpace T]
    [IsTopologicalRing T] {c₁ c₂ c₃ : T} : ContinuousMul (QuaternionAlgebra T c₁ c₂ c₃) where
  continuous_mul := by
    rw [continuous_induced_rng]
    have hp : Continuous (QuaternionAlgebra.equivTuple c₁ c₂ c₃ :
        QuaternionAlgebra T c₁ c₂ c₃ → Fin 4 → T) := continuous_induced_dom
    have h0 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.re := (continuous_apply 0).comp hp
    have h1 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imI := (continuous_apply 1).comp hp
    have h2 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imJ := (continuous_apply 2).comp hp
    have h3 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imK := (continuous_apply 3).comp hp
    refine continuous_pi fun i ↦ ?_; fin_cases i
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).re; simp only [QuaternionAlgebra.re_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imI; simp only [QuaternionAlgebra.imI_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imJ; simp only [QuaternionAlgebra.imJ_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imK; simp only [QuaternionAlgebra.imK_mul]; fun_prop

private lemma trace_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    [∀ i, Module.Free R (W i)] [∀ i, Module.Finite R (W i)]
    (A : (∀ i, W i) →ₗ[R] (∀ i, W i)) :
    LinearMap.trace R (∀ i, W i) A =
      ∑ i : ι, LinearMap.trace R (W i) ((LinearMap.proj i).comp (A.comp (LinearMap.single R W i))) := by
  have hA : A = ∑ i : ι, (A.comp (LinearMap.single R W i)).comp (LinearMap.proj i) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    rw [← map_sum, show (∑ i : ι, Pi.single i (x i)) = x by ext j; simp]
  conv_lhs => rw [hA, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.trace_comp_comm' _ _

omit [IsTotallyReal F] in
private lemma mem_cosetStab_iff {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {g : D.QuatAdelic} {γ : D.Carrierˣ} : γ ∈ D.cosetStab K g ↔ g⁻¹ * D.diagEmb γ * g ∈ K := by
  change D.diagEmb γ ∈ K.map (MulAut.conj g).toMonoidHom ↔ _
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [show g⁻¹ * D.diagEmb γ * g = u by rw [← h]; group], fun h ↦ ⟨_, h, by group⟩⟩

omit [IsTotallyReal F] in
private lemma centerUnitsIn_le_cosetStab {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (g : D.QuatAdelic) : D.centerUnitsIn K ≤ D.cosetStab K g := fun γ ⟨⟨a, ha⟩, hK⟩ ↦ by
  have hval : (D.diagEmb γ : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) := by
    rw [← ha]; ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
  have hcomm : g * D.diagEmb γ = D.diagEmb γ * g := Units.ext <| by
    simp only [Units.val_mul]
    change (g : D.AdelicRing) * (D.diagEmb γ : D.AdelicRing) = (D.diagEmb γ : D.AdelicRing) * (g : D.AdelicRing)
    rw [hval, Algebra.commutes]
  rw [mem_cosetStab_iff, mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]; exact hK

omit [IsTotallyReal F] in
private lemma phi_mul_cosetStab {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (g : D.QuatAdelic) (γ δ : D.Carrierˣ)
    (hδ : δ ∈ D.cosetStab K g) : φ (g⁻¹ * D.diagEmb (γ * δ) * g) = φ (g⁻¹ * D.diagEmb γ * g) := by
  rw [map_mul, show g⁻¹ * (D.diagEmb γ * D.diagEmb δ) * g = (g⁻¹ * D.diagEmb γ * g) * (g⁻¹ * D.diagEmb δ * g) by group]
  exact hφ.2.1 _ (mem_cosetStab_iff.mp hδ) _

private def fixedSubspace (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (q : QuatDoubleCoset D K) : Submodule ℂ (QuatWeightSpace F w) where
  carrier := {v | ∀ γ ∈ D.cosetStab K q.out, D.weightRep w γ v = v}
  add_mem' h₁ h₂ γ hγ := by simp [h₁ γ hγ, h₂ γ hγ]
  zero_mem' _ _ := by simp
  smul_mem' _ _ h γ hγ := by simp [h γ hγ]

private def definiteFormsEquivPi (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) :
    DefiniteQuatForms D w K ≃ₗ[ℂ] (∀ q : QuatDoubleCoset D K, fixedSubspace D w K q) :=
  let toFixed : DefiniteQuatForms D w K →ₗ[ℂ] (∀ q : QuatDoubleCoset D K, fixedSubspace D w K q) :=
    { toFun f q := ⟨f.1 q.out, fun γ hγ ↦ by
        rw [← f.2.2.1 γ q.out, show D.diagEmb γ * q.out = q.out * (q.out⁻¹ * D.diagEmb γ * q.out) by group,
          f.2.2.2 _ (mem_cosetStab_iff.mp hγ) q.out]⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let fromFun (v : ∀ q : QuatDoubleCoset D K, fixedSubspace D w K q) (g : D.QuatAdelic) : QuatWeightSpace F w :=
    D.weightRep w (quatDoubleCoset_eq_exists (D := D) (K := K) g).choose
      (v (Quotient.mk (quatDoubleCosetSetoid D K) g)).1
  have hfromFun_eq (v : ∀ q : QuatDoubleCoset D K, fixedSubspace D w K q) (g : D.QuatAdelic)
      (γ : D.Carrierˣ) (u : K)
      (hg : g = D.diagEmb γ * (Quotient.mk (quatDoubleCosetSetoid D K) g).out * (u : D.QuatAdelic)) :
      fromFun v g = D.weightRep w γ (v (Quotient.mk (quatDoubleCosetSetoid D K) g)).1 := by
    let q := Quotient.mk (quatDoubleCosetSetoid D K) g
    let γ₀ := (quatDoubleCoset_eq_exists (D := D) (K := K) g).choose
    let u₀ := (quatDoubleCoset_eq_exists (D := D) (K := K) g).choose_spec.choose
    have hg₀ : g = D.diagEmb γ₀ * q.out * (u₀ : D.QuatAdelic) :=
      (quatDoubleCoset_eq_exists (D := D) (K := K) g).choose_spec.choose_spec
    have hstab : γ₀⁻¹ * γ ∈ D.cosetStab K q.out := by
      rw [mem_cosetStab_iff, map_mul, map_inv]
      have h1 : D.diagEmb γ * q.out = g * (u : D.QuatAdelic)⁻¹ := by dsimp [q]; (conv_rhs => rw [hg]); group
      have h2 : D.diagEmb γ₀ * q.out = g * (u₀ : D.QuatAdelic)⁻¹ := by (conv_rhs => rw [hg₀]); group
      rw [show q.out⁻¹ * ((D.diagEmb γ₀)⁻¹ * D.diagEmb γ) * q.out =
          (D.diagEmb γ₀ * q.out)⁻¹ * (D.diagEmb γ * q.out) by group, h1, h2,
        show (g * (u₀ : D.QuatAdelic)⁻¹)⁻¹ * (g * (u : D.QuatAdelic)⁻¹) =
          (u₀ : D.QuatAdelic) * (u : D.QuatAdelic)⁻¹ by group]
      exact K.mul_mem u₀.2 (K.inv_mem u.2)
    calc fromFun v g = D.weightRep w γ₀ (v q).1 := rfl
      _ = D.weightRep w γ₀ (D.weightRep w (γ₀⁻¹ * γ) (v q).1) := by rw [(v q).2 (γ₀⁻¹ * γ) hstab]
      _ = (D.weightRep w γ₀ * D.weightRep w (γ₀⁻¹ * γ)) (v q).1 := rfl
      _ = D.weightRep w γ (v q).1 := by rw [← map_mul, mul_inv_cancel_left]
  have hmem (v : ∀ q : QuatDoubleCoset D K, fixedSubspace D w K q) : fromFun v ∈ DefiniteQuatForms D w K := by
    have hright : ∀ u ∈ K, ∀ g : D.QuatAdelic, fromFun v (g * u) = fromFun v g := fun u hu g ↦ by
      have hq : Quotient.mk (quatDoubleCosetSetoid D K) (g * u) = Quotient.mk _ g :=
        (Quotient.sound (s := quatDoubleCosetSetoid D K) ⟨1, ⟨u, hu⟩, by simp⟩).symm
      obtain ⟨γ₀, u₀, hg₀⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) g
      have hgu : g * u = D.diagEmb γ₀ * (Quotient.mk (quatDoubleCosetSetoid D K) (g * u)).out *
          ((⟨(u₀ : D.QuatAdelic) * u, K.mul_mem u₀.2 hu⟩ : K) : D.QuatAdelic) := by
        rw [hq]; (conv_lhs => rw [hg₀]); group
      rw [hfromFun_eq v (g * u) γ₀ _ hgu, hq, hfromFun_eq v g γ₀ u₀ hg₀]
    refine ⟨(IsLocallyConstant.iff_exists_open (fromFun v)).mpr fun g ↦
      ⟨(fun x ↦ g⁻¹ * x) ⁻¹' (K : Set D.QuatAdelic), hopen.preimage (continuous_const_mul g⁻¹),
        by simp [K.one_mem], fun x hx ↦ by rw [show x = g * (g⁻¹ * x) by group]; exact hright _ hx g⟩,
      fun γ g ↦ ?_, hright⟩
    have hq : Quotient.mk (quatDoubleCosetSetoid D K) (D.diagEmb γ * g) = Quotient.mk _ g :=
      (Quotient.sound (s := quatDoubleCosetSetoid D K) ⟨γ, 1, by simp⟩).symm
    obtain ⟨γ₀, u₀, hg₀⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) g
    have hγg : D.diagEmb γ * g = D.diagEmb (γ * γ₀) *
        (Quotient.mk (quatDoubleCosetSetoid D K) (D.diagEmb γ * g)).out * (u₀ : D.QuatAdelic) := by
      rw [hq]; (conv_lhs => rw [hg₀]); rw [map_mul]; group
    rw [hfromFun_eq v (D.diagEmb γ * g) (γ * γ₀) u₀ hγg, hq, map_mul]
    change (D.weightRep w γ) ((D.weightRep w γ₀) (v (Quotient.mk (quatDoubleCosetSetoid D K) g)).1) = _
    rw [hfromFun_eq v g γ₀ u₀ hg₀]
  LinearEquiv.ofLinearMap toFixed
    { toFun v := ⟨fromFun v, hmem v⟩, map_add' _ _ := by ext; simp [fromFun],
      map_smul' _ _ := by ext; simp [fromFun] }
    (by ext v q idx; change fromFun v q.out idx = (v q).1 idx
        rw [hfromFun_eq v q.out 1 1 (by simp [Quotient.out_eq q]), Quotient.out_eq q, map_one]; rfl)
    (by ext f g idx; obtain ⟨γ, u, hg⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) g
        change fromFun (toFixed f) g idx = f.1 g idx; rw [hfromFun_eq _ g γ u hg]
        have h1 : (toFixed f (Quotient.mk (quatDoubleCosetSetoid D K) g)).1 =
            f.1 (Quotient.mk (quatDoubleCosetSetoid D K) g).out := rfl
        rw [h1, ← f.2.2.1 γ, ← f.2.2.2 u u.2, ← hg])

omit [IsTotallyReal F] in
private lemma definiteFormsEquivPi_apply (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (f : DefiniteQuatForms D w K) (q : QuatDoubleCoset D K) :
    (definiteFormsEquivPi D w K hopen f q).1 = f.1 q.out := rfl

private lemma trace_block_eq (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : ∀ γ ∈ D.centerUnitsIn K, D.weightRep (QuatWeight.parallel k) γ = 1)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    [DecidableEq (QuatDoubleCoset D K)] (q : QuatDoubleCoset D K) :
    let w := QuatWeight.parallel (F := F) k
    let E := definiteFormsEquivPi D w K hopen
    let T := (quatConvLin D w K hφ).restrict (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D _ K hφ hf)
    let A_q := (LinearMap.proj q).comp ((E.conj T).comp (LinearMap.single ℂ _ q))
    ∃ T_q : Finset (D.Carrierˣ ⧸ D.centerUnitsIn K),
      (∀ g ∉ T_q, φ (q.out⁻¹ * D.diagEmb g.out * q.out) = 0) ∧
      LinearMap.trace ℂ (fixedSubspace D w K q) A_q =
        (D.stabProjCard K q.out : ℂ)⁻¹ *
          ∑ g ∈ T_q, φ (q.out⁻¹ * D.diagEmb g.out * q.out) *
            LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w g.out) := by
  classical
  intro w E T A_q
  let V := QuatWeightSpace F w; let Z := D.centerUnitsIn K; let Γ := D.cosetStab K q.out
  let G := D.Carrierˣ ⧸ Z
  let ρ : G →* (V →ₗ[ℂ] V) := QuotientGroup.lift Z (D.weightRep w) hZ
  have hρ_out (g : G) : ρ g = D.weightRep w g.out := by
    conv_lhs => rw [← QuotientGroup.out_eq' g]
    exact QuotientGroup.lift_mk (N := Z) (φ := D.weightRep w) (HN := hZ) g.out
  let H_q : Subgroup G := Γ.map (QuotientGroup.mk' Z)
  let ψ : Γ →* G := (QuotientGroup.mk' Z).comp Γ.subtype
  have hψ_range : ψ.range = H_q := by
    ext x; exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩
  have hψ_ker : ψ.ker = Z.subgroupOf Γ := by
    ext x; change (QuotientGroup.mk (x : D.Carrierˣ) : G) = 1 ↔ (x : D.Carrierˣ) ∈ Z
    exact QuotientGroup.eq_one_iff _
  have he_H : (Γ ⧸ Z.subgroupOf Γ) ≃ H_q :=
    ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivRange ψ)).trans (MulEquiv.subgroupCongr hψ_range)
  have _ : Finite (Γ ⧸ Z.subgroupOf Γ) := finite_cosetStab_quot D hdef K hopen hcpt q.out
  let _instFintypeH : Fintype H_q := @Fintype.ofFinite _ (Finite.of_equiv _ he_H)
  have hcard_H : Fintype.card H_q = D.stabProjCard K q.out := by
    rw [Fintype.card_eq_nat_card, QuatAlg.stabProjCard]; exact (Nat.card_congr he_H).symm
  have hcard_ne : (D.stabProjCard K q.out : ℂ) ≠ 0 := hcard_H ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P_q : V →ₗ[ℂ] V := (D.stabProjCard K q.out : ℂ)⁻¹ • ∑ h : H_q, ρ h.1
  have hP_mem (u : V) : P_q u ∈ fixedSubspace D w K q := fun γ hγ ↦ by
    let h₀ : H_q := ⟨QuotientGroup.mk γ, Subgroup.mem_map_of_mem _ hγ⟩
    change (ρ h₀.1) (P_q u) = P_q u
    simp only [P_q, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; congr 1
    calc ∑ h : H_q, (ρ h₀.1) ((ρ h.1) u) = ∑ h : H_q, ρ (h₀ * h).1 u :=
          Finset.sum_congr rfl fun h _ ↦ by change (ρ h₀.1 * ρ h.1) u = _; rw [← map_mul]; rfl
      _ = ∑ h : H_q, ρ h.1 u := Equiv.sum_comp (Equiv.mulLeft h₀) (fun h : H_q ↦ ρ h.1 u)
  have hP_fix (v : fixedSubspace D w K q) : P_q v.1 = v.1 := by
    have hterm (h : H_q) : ρ h.1 v.1 = v.1 := by obtain ⟨γ, hγ, hγ_eq⟩ := h.2; rw [← hγ_eq]; exact v.2 γ hγ
    simp only [P_q, LinearMap.smul_apply, LinearMap.sum_apply, hterm, Finset.sum_const, Finset.card_univ, hcard_H]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  let ι_q : D.Carrierˣ ⧸ Γ → D.QuatAdelic ⧸ K := fun x ↦
    Quotient.liftOn' x (fun γ ↦ QuotientGroup.mk (q.out⁻¹ * D.diagEmb γ * q.out)) fun γ₁ γ₂ h ↦
      QuotientGroup.eq.mpr <| by
        rw [show (q.out⁻¹ * D.diagEmb γ₁ * q.out)⁻¹ * (q.out⁻¹ * D.diagEmb γ₂ * q.out) =
          q.out⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * q.out by rw [map_mul, map_inv]; group]
        exact mem_cosetStab_iff.mp (QuotientGroup.leftRel_apply.mp h)
  have hι_mk (γ : D.Carrierˣ) : ι_q (QuotientGroup.mk γ) = QuotientGroup.mk (q.out⁻¹ * D.diagEmb γ * q.out) := rfl
  have hι_inj : Function.Injective ι_q := fun x₁ x₂ h ↦ by
    induction x₁ using Quotient.inductionOn' with | h γ₁ =>
    induction x₂ using Quotient.inductionOn' with | h γ₂ =>
    apply QuotientGroup.eq.mpr; have hK := QuotientGroup.eq.mp h
    rw [show (q.out⁻¹ * D.diagEmb γ₁ * q.out)⁻¹ * (q.out⁻¹ * D.diagEmb γ₂ * q.out) =
      q.out⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * q.out by rw [map_mul, map_inv]; group] at hK
    exact mem_cosetStab_iff.mpr hK
  have hι_out (x : D.Carrierˣ ⧸ Γ) :
      ∃ u : K, (ι_q x).out = q.out⁻¹ * D.diagEmb x.out * q.out * (u : D.QuatAdelic) := by
    have hx : ι_q x = QuotientGroup.mk (q.out⁻¹ * D.diagEmb x.out * q.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' x, hι_mk]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (q.out⁻¹ * D.diagEmb x.out * q.out)
    exact ⟨u, hx ▸ hu⟩
  have hrange_ι (r : D.QuatAdelic ⧸ K) :
      Quotient.mk (quatDoubleCosetSetoid D K) (q.out * r.out) = q ↔ r ∈ Set.range ι_q := by
    refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    · obtain ⟨γ, u, hu⟩ := Quotient.eq.mp (h.trans (Quotient.out_eq q).symm)
      refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
      rw [hι_mk, ← QuotientGroup.out_eq' r]; apply QuotientGroup.eq.mpr
      have hmul : q.out * r.out = D.diagEmb γ⁻¹ * q.out * (u : D.QuatAdelic)⁻¹ := by
        calc q.out * r.out = (D.diagEmb γ)⁻¹ * (D.diagEmb γ * (q.out * r.out) * u) * (u : D.QuatAdelic)⁻¹ := by group
          _ = D.diagEmb γ⁻¹ * q.out * (u : D.QuatAdelic)⁻¹ := by rw [← hu, map_inv]
      rw [show (q.out⁻¹ * D.diagEmb γ⁻¹ * q.out)⁻¹ * r.out = q.out⁻¹ * (D.diagEmb γ⁻¹)⁻¹ * (q.out * r.out) by group,
        hmul, show q.out⁻¹ * (D.diagEmb γ⁻¹)⁻¹ * (D.diagEmb γ⁻¹ * q.out * (u : D.QuatAdelic)⁻¹) =
          (u : D.QuatAdelic)⁻¹ by group]
      exact K.inv_mem u.2
    · obtain ⟨u, hu⟩ := hι_out x
      exact ((Quotient.sound (s := quatDoubleCosetSetoid D K) ⟨x.out, u, by rw [hu]; group⟩).symm).trans
        (Quotient.out_eq q)
  let S_K : Finset (D.QuatAdelic ⧸ K) := hφ.2.2.toFinset
  let S_q : Finset (D.Carrierˣ ⧸ Γ) := S_K.preimage ι_q hι_inj.injOn
  let B_q : V →ₗ[ℂ] V := ∑ x ∈ S_q, φ (q.out⁻¹ * D.diagEmb x.out * q.out) • ρ (QuotientGroup.mk x.out)
  have hB_eq (v : fixedSubspace D w K q) : (A_q v).1 = B_q v.1 := by
    let f : DefiniteQuatForms D w K := E.symm (Pi.single q v)
    have hf_eq : E f = Pi.single q v := E.apply_symm_apply (Pi.single q v)
    have hf_out : f.1 q.out = v.1 := by
      rw [← definiteFormsEquivPi_apply D w K hopen f q]; change (E f q).1 = v.1; rw [hf_eq, Pi.single_eq_same]
    rw [show (A_q v).1 = (E (T f) q).1 from rfl, definiteFormsEquivPi_apply]
    change ∑' r : D.QuatAdelic ⧸ K, φ r.out • f.1 (q.out * r.out) = B_q v.1
    rw [tsum_eq_sum (s := S_K) fun r hr ↦ by simp [show φ r.out = 0 by simpa [S_K, Set.Finite.mem_toFinset] using hr]]
    have hzero_out (r : D.QuatAdelic ⧸ K) (hr : r ∉ Set.range ι_q) : φ r.out • f.1 (q.out * r.out) = 0 := by
      have hnq : Quotient.mk (quatDoubleCosetSetoid D K) (q.out * r.out) ≠ q := fun h ↦ hr ((hrange_ι r).mp h)
      obtain ⟨γ, u, hu⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) (q.out * r.out)
      have hval : f.1 (Quotient.mk (quatDoubleCosetSetoid D K) (q.out * r.out)).out = 0 := by
        rw [← definiteFormsEquivPi_apply D w K hopen f]
        exact congrArg Subtype.val (by
          change E f (Quotient.mk (quatDoubleCosetSetoid D K) (q.out * r.out)) = 0
          rw [hf_eq, Pi.single_eq_of_ne hnq])
      rw [hu, f.2.2.2 u u.2, f.2.2.1, hval, map_zero, smul_zero]
    rw [← Finset.sum_filter_of_ne (p := fun r ↦ r ∈ Set.range ι_q) fun r _ hne ↦ by_contra fun hr ↦ hne (hzero_out r hr)]
    have hbij : ∑ x ∈ S_q, φ (q.out⁻¹ * D.diagEmb x.out * q.out) • ρ (QuotientGroup.mk x.out) v.1 =
        ∑ r ∈ S_K.filter (fun r ↦ r ∈ Set.range ι_q), φ r.out • f.1 (q.out * r.out) :=
      Finset.sum_nbij' (fun x ↦ ι_q x) (fun r ↦ if h : r ∈ Set.range ι_q then h.choose else QuotientGroup.mk 1)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hx, ⟨x, rfl⟩⟩)
        (fun r hr ↦ by obtain ⟨hrK, hr_r⟩ := Finset.mem_filter.mp hr; simp only [hr_r, ↓reduceDIte]
                       rw [Finset.mem_preimage, hr_r.choose_spec]; exact hrK)
        (fun x _ ↦ by have hrx : ι_q x ∈ Set.range ι_q := ⟨x, rfl⟩; simp only [hrx, ↓reduceDIte]; exact hι_inj hrx.choose_spec)
        (fun r hr ↦ by have hr_r := (Finset.mem_filter.mp hr).2; simp only [hr_r, ↓reduceDIte]; exact hr_r.choose_spec)
        (fun x _ ↦ by obtain ⟨u, hu⟩ := hι_out x; rw [hu, hφ.2.1 u u.2,
                         show q.out * (q.out⁻¹ * D.diagEmb x.out * q.out * (u : D.QuatAdelic)) =
                           (D.diagEmb x.out * q.out) * (u : D.QuatAdelic) by group, f.2.2.2 u u.2, f.2.2.1, hf_out]; rfl)
    rw [← hbij]; simp only [B_q, LinearMap.sum_apply, LinearMap.smul_apply]
  have htrace_comp : LinearMap.trace ℂ (fixedSubspace D w K q) A_q = LinearMap.trace ℂ V (B_q.comp P_q) := by
    have hA_eq : A_q = (P_q.codRestrict (fixedSubspace D w K q) hP_mem).comp (B_q.comp (fixedSubspace D w K q).subtype) := by
      ext v idx; refine congrFun (congrArg Subtype.val (Subtype.ext ?_)) idx
      change (A_q v).1 = P_q (B_q v.1); rw [← hB_eq v, hP_fix (A_q v)]
    rw [hA_eq, LinearMap.trace_comp_comm', LinearMap.comp_assoc]; congr 1
  let π_q : G → D.Carrierˣ ⧸ Γ := fun g ↦ Quotient.liftOn' g (QuotientGroup.mk (s := Γ)) fun _ _ h ↦
    QuotientGroup.eq.mpr (centerUnitsIn_le_cosetStab q.out (QuotientGroup.leftRel_apply.mp h))
  have hπ_mul_H (x : D.Carrierˣ ⧸ Γ) (h : H_q) : π_q (QuotientGroup.mk x.out * h.1) = x := by
    obtain ⟨δ, hδ, hδ_eq⟩ := h.2; rw [← hδ_eq]; change QuotientGroup.mk (x.out * δ) = x
    rw [← QuotientGroup.out_eq' x]; exact QuotientGroup.eq.mpr (by simpa using hδ)
  have hmul_inj : Function.Injective (fun p : (D.Carrierˣ ⧸ Γ) × H_q ↦ QuotientGroup.mk p.1.out * p.2.1) := by
    rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ heq
    have hx : x₁ = x₂ := by have h1 := congrArg π_q heq; rwa [hπ_mul_H, hπ_mul_H] at h1
    subst hx; exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  have hφ_coset (x : D.Carrierˣ ⧸ Γ) (h : H_q) :
      φ (q.out⁻¹ * D.diagEmb (QuotientGroup.mk x.out * h.1).out * q.out) = φ (q.out⁻¹ * D.diagEmb x.out * q.out) := by
    obtain ⟨δ, hδ, hδ_eq⟩ := h.2; rw [← hδ_eq]
    have hZ_mem : (x.out * δ)⁻¹ * (QuotientGroup.mk (s := Z) x.out * (QuotientGroup.mk' Z) δ).out ∈ Z := by
      apply QuotientGroup.eq.mp; rw [QuotientGroup.out_eq']; rfl
    have h_out : (QuotientGroup.mk (s := Z) x.out * (QuotientGroup.mk' Z) δ).out =
        x.out * (δ * ((x.out * δ)⁻¹ * (QuotientGroup.mk (s := Z) x.out * (QuotientGroup.mk' Z) δ).out)) := by group
    rw [h_out]
    exact phi_mul_cosetStab hφ q.out x.out _ (Γ.mul_mem hδ (centerUnitsIn_le_cosetStab q.out hZ_mem))
  let T_q : Finset G :=
    (S_q ×ˢ (Finset.univ : Finset H_q)).image (fun p : (D.Carrierˣ ⧸ Γ) × H_q ↦ QuotientGroup.mk p.1.out * p.2.1)
  refine ⟨T_q, fun g hg ↦ ?_, ?_⟩
  · by_contra hne; let x : D.Carrierˣ ⧸ Γ := π_q g
    have hπ_g : QuotientGroup.mk (s := Γ) g.out = x := by
      change π_q (QuotientGroup.mk g.out) = x; rw [QuotientGroup.out_eq']
    have hx_rel : x.out⁻¹ * g.out ∈ Γ := QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq', hπ_g])
    have hφ_x : φ (q.out⁻¹ * D.diagEmb x.out * q.out) ≠ 0 := by
      rwa [← phi_mul_cosetStab hφ q.out x.out (x.out⁻¹ * g.out) hx_rel, mul_inv_cancel_left]
    have hxS : x ∈ S_q := by
      obtain ⟨u, hu⟩ := hι_out x; dsimp only [S_q, S_K]; rw [Finset.mem_preimage, Set.Finite.mem_toFinset]
      change φ (ι_q x).out ≠ 0; rwa [hu, hφ.2.1 u u.2]
    let h_el : H_q := ⟨QuotientGroup.mk (x.out⁻¹ * g.out), Subgroup.mem_map_of_mem _ hx_rel⟩
    have hg_eq : QuotientGroup.mk x.out * h_el.1 = g := by
      change QuotientGroup.mk (x.out * (x.out⁻¹ * g.out)) = g; rw [mul_inv_cancel_left, QuotientGroup.out_eq']
    exact hg (Finset.mem_image.mpr ⟨(x, h_el), Finset.mem_product.mpr ⟨hxS, Finset.mem_univ _⟩, hg_eq⟩)
  · have hBP : B_q.comp P_q = (D.stabProjCard K q.out : ℂ)⁻¹ •
        ∑ g ∈ T_q, φ (q.out⁻¹ * D.diagEmb g.out * q.out) • ρ g := by
      have hsum_img : ∑ g ∈ T_q, φ (q.out⁻¹ * D.diagEmb g.out * q.out) • ρ g =
          ∑ p ∈ S_q ×ˢ (Finset.univ : Finset H_q),
            φ (q.out⁻¹ * D.diagEmb p.1.out * q.out) • ρ (QuotientGroup.mk p.1.out * p.2.1) := by
        rw [Finset.sum_image (g := fun p : (D.Carrierˣ ⧸ Γ) × H_q ↦ QuotientGroup.mk p.1.out * p.2.1)
          (fun _ _ _ _ h ↦ hmul_inj h)]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [hφ_coset p.1 p.2]
      refine LinearMap.ext fun u ↦ ?_
      simp only [B_q, P_q, hsum_img, Finset.sum_product, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, map_smul, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      congr 2; change (ρ (QuotientGroup.mk x.out) * ρ h.1) u = _; rw [← map_mul]
    rw [htrace_comp, hBP, map_smul, smul_eq_mul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul, smul_eq_mul, hρ_out g]

theorem trace_quatConvOp_eq_orbitalSum (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : ∀ γ ∈ D.centerUnitsIn K, D.weightRep (QuatWeight.parallel k) γ = 1)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    (Set.Finite {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits) | quatOrbitalTerm D k K φ c ≠ 0}) ∧
      LinearMap.trace ℂ (DefiniteQuatForms D (QuatWeight.parallel k) K)
        ((quatConvLin D (QuatWeight.parallel k) K hφ).restrict
          (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D _ K hφ hf)) =
        ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits), quatOrbitalTerm D k K φ c := by
  classical
  have : Finite (QuatDoubleCoset D K) := D.finite_quatDoubleCoset_of_definite hdef K hopen
  have : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  let w := QuatWeight.parallel (F := F) k; let E := definiteFormsEquivPi D w K hopen
  let T := (quatConvLin D w K hφ).restrict (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D _ K hφ hf)
  let G := D.Carrierˣ ⧸ D.centerUnitsIn K
  let toConj : G → ConjClasses (D.Carrierˣ ⧸ D.centerUnits) := fun g ↦
    ConjClasses.mk (QuotientGroup.map (D.centerUnitsIn K) D.centerUnits (MonoidHom.id _) inf_le_left g)
  have hblocks (q : QuatDoubleCoset D K) := trace_block_eq D hdef k K hopen hcpt hZ hφ q
  let T_q : QuatDoubleCoset D K → Finset G := fun q ↦ (hblocks q).choose
  let T_all : Finset G := Finset.univ.biUnion T_q
  let C_all : Finset (ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) := T_all.image toConj
  have hvanish_g (q : QuatDoubleCoset D K) (g : G) (hg : g ∉ T_all) :
      φ (q.out⁻¹ * D.diagEmb g.out * q.out) = 0 :=
    (hblocks q).choose_spec.1 g fun hmem ↦ hg (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hmem⟩)
  have hvanish_c (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) (hc : c ∉ C_all) :
      quatOrbitalTerm D k K φ c = 0 := by
    simp only [quatOrbitalTerm]
    have hterm (q : QuatDoubleCoset D K) (γ : {x : G // toConj x = c}) :
        φ (q.out⁻¹ * D.diagEmb γ.1.out * q.out) = 0 :=
      hvanish_g q γ.1 fun hmem ↦ hc (Finset.mem_image.mpr ⟨γ.1, hmem, γ.2⟩)
    simp [hterm]
  refine ⟨C_all.finite_toSet.subset fun c hc ↦ by by_contra hc_not; exact hc (hvanish_c c hc_not), ?_⟩
  have htr_eq : LinearMap.trace ℂ (DefiniteQuatForms D w K) T =
      ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
        ∑ g ∈ T_all, φ (q.out⁻¹ * D.diagEmb g.out * q.out) *
          LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w g.out) := by
    rw [← LinearMap.trace_conj' T E, trace_pi (E.conj T)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [(hblocks q).choose_spec.2]; congr 1
    exact Finset.sum_subset (Finset.subset_biUnion_of_mem T_q (Finset.mem_univ q)) fun g _ hg ↦ by
      rw [(hblocks q).choose_spec.1 g hg, zero_mul]
  have horb (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) :
      quatOrbitalTerm D k K φ c = ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
        ∑ g ∈ T_all with toConj g = c, φ (q.out⁻¹ * D.diagEmb g.out * q.out) *
          LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w g.out) := by
    simp only [quatOrbitalTerm, tsum_fintype]; refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
    let S_c : Finset {x : G // toConj x = c} := (T_all.filter (fun g ↦ toConj g = c)).subtype (fun x ↦ toConj x = c)
    rw [tsum_eq_sum (s := S_c) fun γ hγ ↦ by
      rw [hvanish_g q γ.1 fun hm ↦ hγ (by simp [S_c, Finset.mem_subtype, Finset.mem_filter, hm, γ.2]), zero_mul]]
    exact Finset.sum_nbij (fun x ↦ x.1) (fun x hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_subtype.mpr hg, rfl⟩) (fun _ _ ↦ rfl)
  rw [htr_eq, tsum_eq_sum (s := C_all) fun c hc ↦ hvanish_c c hc]; simp_rw [horb]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  exact (Finset.sum_fiberwise_of_maps_to (fun g hg ↦ Finset.mem_image.mpr ⟨g, hg, rfl⟩) _).symm

end Lib.HilbertGalois
