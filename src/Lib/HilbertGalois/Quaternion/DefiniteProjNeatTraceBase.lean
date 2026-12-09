module

public import Lib.HilbertGalois.Quaternion.LocalGlobalMembership
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.MaximalLocalOrders
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- For an indefinite `D_{v₀}` with `D_{v₀}.ramFinPlaces = {v₀}`, there exist a global maximal
order `𝒪₀` and local splittings `φ_indef` at all `w ≠ v₀` aligning `D_{v₀}.localOrder 𝒪₀ w` with
`M₂(New.LocInt w)`. -/
theorem exists_aligned_maximalOrder_ramAt_one (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : D.ramFinPlaces = {v₀}) :
    ∃ (𝒪₀ : D.QuatOrder)
      (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
        D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)),
      D.IsMaximalOrder 𝒪₀ ∧
      (∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D.atFinPlace w),
        x ∈ D.localOrder 𝒪₀ w ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
            M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x) := by
  obtain ⟨𝒪₀, h𝒪₀⟩ := D.exists_maximalOrder
  let _ := ‹NumberField.IsTotallyReal F›
  have hsplit : ∀ w : New.FinPlace F, w ≠ v₀ → D.IsSplitAtFinPlace w := fun w hw ↦ by
    by_contra hns
    have hmem : w ∈ D.ramFinPlaces := hns
    rw [hram, Set.mem_singleton_iff] at hmem
    exact hw hmem
  choose φ_indef hφ using fun (w : New.FinPlace F) (hw : w ≠ v₀) ↦
    D.localOrder_maximal_eq_matrixInt h𝒪₀ w (hsplit w hw)
  refine ⟨𝒪₀, φ_indef, h𝒪₀, fun w hw x ↦ ?_⟩
  rw [hφ w hw]
  simp only [QuatAlg.localConjOrder, Subring.mem_mk, Units.val_one,
    Units.inv_eq_val_inv, inv_one, mul_one, one_mul]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, hM.symm⟩, fun ⟨M, hM⟩ ↦ ⟨M, hM.symm⟩⟩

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
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).re
      simp only [QuaternionAlgebra.re_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imI
      simp only [QuaternionAlgebra.imI_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imJ
      simp only [QuaternionAlgebra.imJ_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imK
      simp only [QuaternionAlgebra.imK_mul]; fun_prop

omit [IsTotallyReal F] in
lemma cosetStab_eq_centerUnitsIn_of_projNeat (D : QuatAlg F)
    {K₀ : Subgroup D.QuatAdelic} (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (g : D.QuatAdelic) : D.cosetStab K₀ g = D.centerUnitsIn K₀ := by
  refine le_antisymm (fun γ hγ ↦ ⟨hneat g hγ, ?_⟩) (quat_centerUnitsIn_le_cosetStab g)
  have hcomm := quat_diagEmb_center_comm D (hneat g hγ) g
  have hk := quat_mem_cosetStab_iff.mp hγ
  rwa [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul] at hk

def definiteFormsEquivPiNeat (D : QuatAlg F) (w : QuatWeight F)
    (K₀ : Subgroup D.QuatAdelic) (hopen : IsOpen (K₀ : Set D.QuatAdelic))
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (hZ : ∀ γ ∈ D.centerUnitsIn K₀, D.weightRep w γ = 1) :
    DefiniteQuatForms D w K₀ ≃ₗ[ℂ] (QuatDoubleCoset D K₀ → QuatWeightSpace F w) :=
  let toPi : DefiniteQuatForms D w K₀ →ₗ[ℂ] (QuatDoubleCoset D K₀ → QuatWeightSpace F w) :=
    { toFun f q := f.1 q.out, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let fromFun (v : QuatDoubleCoset D K₀ → QuatWeightSpace F w) (g : D.QuatAdelic) :
      QuatWeightSpace F w :=
    D.weightRep w (quatDoubleCoset_eq_exists (D := D) (K := K₀) g).choose
      (v (Quotient.mk (quatDoubleCosetSetoid D K₀) g))
  have hfromFun_eq (v : QuatDoubleCoset D K₀ → QuatWeightSpace F w) (g : D.QuatAdelic)
      (γ : D.Carrierˣ) (u : K₀)
      (hg : g = D.diagEmb γ * (Quotient.mk (quatDoubleCosetSetoid D K₀) g).out * (u : D.QuatAdelic)) :
      fromFun v g = D.weightRep w γ (v (Quotient.mk (quatDoubleCosetSetoid D K₀) g)) := by
    let q := Quotient.mk (quatDoubleCosetSetoid D K₀) g
    let γ₀ := (quatDoubleCoset_eq_exists (D := D) (K := K₀) g).choose
    let u₀ := (quatDoubleCoset_eq_exists (D := D) (K := K₀) g).choose_spec.choose
    have hg₀ : g = D.diagEmb γ₀ * q.out * (u₀ : D.QuatAdelic) :=
      (quatDoubleCoset_eq_exists (D := D) (K := K₀) g).choose_spec.choose_spec
    have hstab : γ₀⁻¹ * γ ∈ D.centerUnitsIn K₀ := by
      rw [← cosetStab_eq_centerUnitsIn_of_projNeat D hneat q.out, quat_mem_cosetStab_iff,
        map_mul, map_inv]
      have h1 : D.diagEmb γ * q.out = g * (u : D.QuatAdelic)⁻¹ := by
        dsimp [q]; (conv_rhs => rw [hg]); group
      have h2 : D.diagEmb γ₀ * q.out = g * (u₀ : D.QuatAdelic)⁻¹ := by
        (conv_rhs => rw [hg₀]); group
      rw [show q.out⁻¹ * ((D.diagEmb γ₀)⁻¹ * D.diagEmb γ) * q.out =
          (D.diagEmb γ₀ * q.out)⁻¹ * (D.diagEmb γ * q.out) by group, h1, h2,
        show (g * (u₀ : D.QuatAdelic)⁻¹)⁻¹ * (g * (u : D.QuatAdelic)⁻¹) =
          (u₀ : D.QuatAdelic) * (u : D.QuatAdelic)⁻¹ by group]
      exact K₀.mul_mem u₀.2 (K₀.inv_mem u.2)
    calc fromFun v g = D.weightRep w γ₀ (v q) := rfl
      _ = D.weightRep w γ₀ (D.weightRep w (γ₀⁻¹ * γ) (v q)) := by rw [hZ _ hstab]; rfl
      _ = (D.weightRep w γ₀ * D.weightRep w (γ₀⁻¹ * γ)) (v q) := rfl
      _ = D.weightRep w γ (v q) := by rw [← map_mul, mul_inv_cancel_left]
  have hmem (v : QuatDoubleCoset D K₀ → QuatWeightSpace F w) : fromFun v ∈ DefiniteQuatForms D w K₀ := by
    have hright : ∀ u ∈ K₀, ∀ g : D.QuatAdelic, fromFun v (g * u) = fromFun v g := fun u hu g ↦ by
      have hq : Quotient.mk (quatDoubleCosetSetoid D K₀) (g * u) = Quotient.mk _ g :=
        (Quotient.sound (s := quatDoubleCosetSetoid D K₀) ⟨1, ⟨u, hu⟩, by simp⟩).symm
      obtain ⟨γ₀, u₀, hg₀⟩ := quatDoubleCoset_eq_exists (D := D) (K := K₀) g
      have hgu : g * u = D.diagEmb γ₀ * (Quotient.mk (quatDoubleCosetSetoid D K₀) (g * u)).out *
          ((⟨(u₀ : D.QuatAdelic) * u, K₀.mul_mem u₀.2 hu⟩ : K₀) : D.QuatAdelic) := by
        rw [hq]; (conv_lhs => rw [hg₀]); group
      rw [hfromFun_eq v (g * u) γ₀ _ hgu, hq, hfromFun_eq v g γ₀ u₀ hg₀]
    let _ := isTopologicalRing_adelicRing D
    refine ⟨(IsLocallyConstant.iff_exists_open (fromFun v)).mpr fun g ↦
      ⟨(fun x ↦ g⁻¹ * x) ⁻¹' (K₀ : Set D.QuatAdelic), hopen.preimage (continuous_const_mul g⁻¹),
        by simp [K₀.one_mem], fun x hx ↦ by rw [show x = g * (g⁻¹ * x) by group]; exact hright _ hx g⟩,
      fun γ g ↦ ?_, hright⟩
    have hq : Quotient.mk (quatDoubleCosetSetoid D K₀) (D.diagEmb γ * g) = Quotient.mk _ g :=
      (Quotient.sound (s := quatDoubleCosetSetoid D K₀) ⟨γ, 1, by simp⟩).symm
    obtain ⟨γ₀, u₀, hg₀⟩ := quatDoubleCoset_eq_exists (D := D) (K := K₀) g
    have hγg : D.diagEmb γ * g = D.diagEmb (γ * γ₀) *
        (Quotient.mk (quatDoubleCosetSetoid D K₀) (D.diagEmb γ * g)).out * (u₀ : D.QuatAdelic) := by
      rw [hq]; (conv_lhs => rw [hg₀]); rw [map_mul]; group
    rw [hfromFun_eq v (D.diagEmb γ * g) (γ * γ₀) u₀ hγg, hq, map_mul]
    change (D.weightRep w γ) ((D.weightRep w γ₀) (v (Quotient.mk (quatDoubleCosetSetoid D K₀) g))) = _
    rw [hfromFun_eq v g γ₀ u₀ hg₀]
  LinearEquiv.ofLinearMap toPi
    { toFun v := ⟨fromFun v, hmem v⟩, map_add' _ _ := by ext; simp [fromFun],
      map_smul' _ _ := by ext; simp [fromFun] }
    (by ext v q idx; change fromFun v q.out idx = v q idx
        rw [hfromFun_eq v q.out 1 1 (by simp [Quotient.out_eq q]), Quotient.out_eq q, map_one]; rfl)
    (by ext f g idx; obtain ⟨γ, u, hg⟩ := quatDoubleCoset_eq_exists (D := D) (K := K₀) g
        change fromFun (toPi f) g idx = f.1 g idx; rw [hfromFun_eq _ g γ u hg]
        rw [show toPi f (Quotient.mk (quatDoubleCosetSetoid D K₀) g) =
          f.1 (Quotient.mk (quatDoubleCosetSetoid D K₀) g).out from rfl, ← f.2.2.1 γ,
          ← f.2.2.2 u u.2, ← hg])

lemma trace_pi_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Free ℂ W] [Module.Finite ℂ W]
    (A : (ι → W) →ₗ[ℂ] (ι → W)) :
    LinearMap.trace ℂ (ι → W) A =
      ∑ i : ι, LinearMap.trace ℂ W ((LinearMap.proj i).comp (A.comp (LinearMap.single ℂ (fun _ ↦ W) i))) := by
  have hA : A = ∑ i : ι, (A.comp (LinearMap.single ℂ (fun _ ↦ W) i)).comp (LinearMap.proj i) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    rw [← map_sum, show (∑ i : ι, Pi.single i (x i)) = x by ext j; simp]
  conv_lhs => rw [hA, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.trace_comp_comm' _ _

omit [IsTotallyReal F] in
lemma quatEllStabCard_eq_one_of_projNeat (D : QuatAlg F) {K₀ : Subgroup D.QuatAdelic}
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) (δ : D.Carrierˣ)
    (p : D.QuatAdelic) : quatEllStabCard D K₀ δ p = 1 := by
  let Z := D.centerUnitsIn K₀
  let S : Subgroup D.Carrierˣ := quatProjCentralizer D K₀ δ ⊓ D.cosetStab K₀ p
  have hSZ : S = Z := by
    refine le_antisymm (inf_le_right.trans (cosetStab_eq_centerUnitsIn_of_projNeat D hneat p).le)
      (le_inf (fun z hz ↦ ?_) (quat_centerUnitsIn_le_cosetStab p))
    show z * δ * z⁻¹ * δ⁻¹ ∈ Z
    rw [(quat_center_comm D hz.1 δ).symm, mul_inv_cancel_right, mul_inv_cancel]
    exact Z.one_mem
  have hsub : Z.subgroupOf S = ⊤ := eq_top_iff.mpr fun s _ ↦ hSZ ▸ s.2
  change Nat.card (S ⧸ Z.subgroupOf S) = 1
  rw [hsub]
  let e : S ⧸ (⊤ : Subgroup S) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ 1, fun x ↦ by induction x using Quotient.inductionOn' with | h s =>
      exact QuotientGroup.eq.mpr trivial, fun _ ↦ rfl⟩
  exact (Nat.card_congr e).trans Nat.card_unique

omit [IsTotallyReal F] in
lemma quatConjRep_exists (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀))
    (x : D.Carrierˣ ⧸ D.centerUnitsIn K₀) (hx : ConjClasses.mk x = c) :
    ∃ γ : D.Carrierˣ, (QuotientGroup.mk (γ⁻¹ * c.out.out * γ) : D.Carrierˣ ⧸ D.centerUnitsIn K₀) = x := by
  have hmk : ConjClasses.mk c.out = ConjClasses.mk x :=
    (Quotient.out_eq (c : Quotient (IsConj.setoid (D.Carrierˣ ⧸ D.centerUnitsIn K₀)))).trans hx.symm
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
  refine ⟨g⁻¹.out, ?_⟩
  change (QuotientGroup.mk g⁻¹.out)⁻¹ * QuotientGroup.mk c.out.out * QuotientGroup.mk g⁻¹.out = x
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq', inv_inv]
  exact hg

def neatToPair (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (p : QuatDoubleCoset D K₀ × (D.Carrierˣ ⧸ D.centerUnitsIn K₀)) :
    Σ c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀),
      Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out) :=
  let c := ConjClasses.mk p.2
  let γ := (quatConjRep_exists D K₀ c p.2 rfl).choose
  ⟨c, Quotient.mk (quatEllDoubleCosetSetoid D K₀ c.out.out) (D.diagEmb γ * p.1.out)⟩

def neatFromPair (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (z : Σ c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀),
      Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out)) :
    QuatDoubleCoset D K₀ × (D.Carrierˣ ⧸ D.centerUnitsIn K₀) :=
  let q := Quotient.mk (quatDoubleCosetSetoid D K₀) z.2.out
  let α := (quatDoubleCoset_eq_exists (D := D) (K := K₀) z.2.out).choose
  (q, QuotientGroup.mk (α⁻¹ * z.1.out.out * α))

private lemma neatToPair_left_inv_aux (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (q : QuatDoubleCoset D K₀) (x : D.Carrierˣ ⧸ D.centerUnitsIn K₀)
    (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀)) (hc : c = ConjClasses.mk x)
    (γ : D.Carrierˣ) (hγ : (QuotientGroup.mk (γ⁻¹ * c.out.out * γ) : D.Carrierˣ ⧸ D.centerUnitsIn K₀) = x)
    (pq : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out))
    (hpq : pq = Quotient.mk (quatEllDoubleCosetSetoid D K₀ c.out.out) (D.diagEmb γ * q.out))
    (α : D.Carrierˣ) (u' : K₀) (hα : pq.out = D.diagEmb α * (Quotient.mk (quatDoubleCosetSetoid D K₀) pq.out).out * (u' : D.QuatAdelic)) :
    (Quotient.mk (quatDoubleCosetSetoid D K₀) pq.out,
      (QuotientGroup.mk (α⁻¹ * c.out.out * α) : D.Carrierˣ ⧸ D.centerUnitsIn K₀)) = (q, x) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := hc
  let Z := D.centerUnitsIn K₀
  let G := D.Carrierˣ ⧸ Z
  obtain ⟨t, up, hp⟩ := Quotient.exact ((Quotient.out_eq pq).trans hpq).symm
  let q' := Quotient.mk (quatDoubleCosetSetoid D K₀) pq.out
  have hqq' : q' = q := by
    have hp' : pq.out = D.diagEmb (t.1 * γ) * q.out * (up : D.QuatAdelic) := by
      rw [hp, map_mul]; group
    exact ((Quotient.sound (s := quatDoubleCosetSetoid D K₀) ⟨t.1 * γ, up, hp'⟩).symm).trans
      (Quotient.out_eq q)
  have hstab : (t.1 * γ)⁻¹ * α ∈ Z := by
    refine (cosetStab_eq_centerUnitsIn_of_projNeat D hneat q.out).le (quat_mem_cosetStab_iff.mpr ?_)
    rw [map_mul, map_inv]
    have h1 : D.diagEmb (t.1 * γ) * q.out = pq.out * (up : D.QuatAdelic)⁻¹ := by
      rw [hp, map_mul]; group
    have h2 : D.diagEmb α * q.out = pq.out * (u' : D.QuatAdelic)⁻¹ := by
      calc D.diagEmb α * q.out = D.diagEmb α * q'.out := by rw [hqq']
        _ = (D.diagEmb α * q'.out * (u' : D.QuatAdelic)) * (u' : D.QuatAdelic)⁻¹ := by group
        _ = pq.out * (u' : D.QuatAdelic)⁻¹ := by rw [← hα]
    rw [show q.out⁻¹ * ((D.diagEmb (t.1 * γ))⁻¹ * D.diagEmb α) * q.out =
        (D.diagEmb (t.1 * γ) * q.out)⁻¹ * (D.diagEmb α * q.out) by group,
      h1, h2, show (pq.out * (up : D.QuatAdelic)⁻¹)⁻¹ * (pq.out * (u' : D.QuatAdelic)⁻¹) =
        (up : D.QuatAdelic) * (u' : D.QuatAdelic)⁻¹ by group]
    exact K₀.mul_mem up.2 (K₀.inv_mem u'.2)
  have hα_x : (QuotientGroup.mk (α⁻¹ * c.out.out * α) : G) = x := by
    have hmk_α : (QuotientGroup.mk α : G) = QuotientGroup.mk (t.1 * γ) :=
      (QuotientGroup.eq.mpr hstab).symm
    have ht_conj : (QuotientGroup.mk t.1 : G)⁻¹ * QuotientGroup.mk c.out.out * QuotientGroup.mk t.1 =
        QuotientGroup.mk c.out.out := by
      have hqt : (QuotientGroup.mk t.1 : G) * QuotientGroup.mk c.out.out *
          (QuotientGroup.mk t.1)⁻¹ * (QuotientGroup.mk c.out.out)⁻¹ = 1 := by
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
          ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        exact (QuotientGroup.eq_one_iff _).mpr t.2
      have hcomm : (QuotientGroup.mk t.1 : G) * QuotientGroup.mk c.out.out *
          (QuotientGroup.mk t.1)⁻¹ = QuotientGroup.mk c.out.out :=
        mul_inv_eq_one.mp (by simpa [mul_assoc] using hqt)
      calc (QuotientGroup.mk t.1 : G)⁻¹ * QuotientGroup.mk c.out.out * QuotientGroup.mk t.1
          = (QuotientGroup.mk t.1)⁻¹ *
              (QuotientGroup.mk t.1 * QuotientGroup.mk c.out.out * (QuotientGroup.mk t.1)⁻¹) *
              QuotientGroup.mk t.1 := by rw [hcomm]
        _ = QuotientGroup.mk c.out.out := by group
    change (QuotientGroup.mk α)⁻¹ * QuotientGroup.mk c.out.out * QuotientGroup.mk α = x
    rw [hmk_α, QuotientGroup.mk_mul, _root_.mul_inv_rev]
    calc (QuotientGroup.mk γ)⁻¹ * (QuotientGroup.mk t.1)⁻¹ * QuotientGroup.mk c.out.out *
          (QuotientGroup.mk t.1 * QuotientGroup.mk γ)
        = (QuotientGroup.mk γ)⁻¹ *
            ((QuotientGroup.mk t.1)⁻¹ * QuotientGroup.mk c.out.out * QuotientGroup.mk t.1) *
            QuotientGroup.mk γ := by group
      _ = (QuotientGroup.mk γ)⁻¹ * QuotientGroup.mk c.out.out * QuotientGroup.mk γ := by
          rw [ht_conj]
      _ = x := by simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hγ
  exact Prod.ext hqq' hα_x

lemma neatToPair_left_inv (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (p : QuatDoubleCoset D K₀ × (D.Carrierˣ ⧸ D.centerUnitsIn K₀)) :
    neatFromPair D K₀ (neatToPair D K₀ p) = p := by
  rcases p with ⟨q, x⟩
  dsimp only [neatFromPair, neatToPair]
  exact neatToPair_left_inv_aux D K₀ hneat q x (ConjClasses.mk x) rfl
    (quatConjRep_exists D K₀ (ConjClasses.mk x) x rfl).choose
    (quatConjRep_exists D K₀ (ConjClasses.mk x) x rfl).choose_spec
    _ rfl _ _
    (quatDoubleCoset_eq_exists (D := D) (K := K₀)
      (Quotient.mk (quatEllDoubleCosetSetoid D K₀ (ConjClasses.mk x).out.out)
        (D.diagEmb (quatConjRep_exists D K₀ (ConjClasses.mk x) x rfl).choose * q.out)).out).choose_spec.choose_spec

private lemma neatToPair_right_inv_aux (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀))
    (p : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out))
    (α : D.Carrierˣ) (u : K₀)
    (hα : p.out = D.diagEmb α * (Quotient.mk (quatDoubleCosetSetoid D K₀) p.out).out * (u : D.QuatAdelic))
    (γ : D.Carrierˣ)
    (hγ : (QuotientGroup.mk (γ⁻¹ * (ConjClasses.mk (QuotientGroup.mk (α⁻¹ * c.out.out * α) : D.Carrierˣ ⧸ D.centerUnitsIn K₀)).out.out * γ) :
      D.Carrierˣ ⧸ D.centerUnitsIn K₀) = QuotientGroup.mk (α⁻¹ * c.out.out * α)) :
    (⟨ConjClasses.mk (QuotientGroup.mk (α⁻¹ * c.out.out * α) : D.Carrierˣ ⧸ D.centerUnitsIn K₀),
      Quotient.mk (quatEllDoubleCosetSetoid D K₀ (ConjClasses.mk (QuotientGroup.mk (α⁻¹ * c.out.out * α) : D.Carrierˣ ⧸ D.centerUnitsIn K₀)).out.out)
        (D.diagEmb γ * (Quotient.mk (quatDoubleCosetSetoid D K₀) p.out).out)⟩ :
      Σ c0 : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀),
        Quotient (quatEllDoubleCosetSetoid D K₀ c0.out.out)) = ⟨c, p⟩ := by
  let _ := ‹NumberField.IsTotallyReal F›
  let Z := D.centerUnitsIn K₀
  let G := D.Carrierˣ ⧸ Z
  let q := Quotient.mk (quatDoubleCosetSetoid D K₀) p.out
  let x : G := QuotientGroup.mk (α⁻¹ * c.out.out * α)
  have hc' : ConjClasses.mk x = c := by
    have hconj : IsConj (QuotientGroup.mk c.out.out : G) x :=
      isConj_iff.mpr ⟨QuotientGroup.mk α⁻¹, by
        simp only [x, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_inv, mul_assoc]⟩
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm).trans
      (by rw [QuotientGroup.out_eq']; exact Quotient.out_eq (c : Quotient (IsConj.setoid G)))
  let c' := ConjClasses.mk x
  have ht_mem : α * γ⁻¹ ∈ quatProjCentralizer D K₀ c'.out.out := by
    have hγ' : (QuotientGroup.mk (γ⁻¹ * c'.out.out * γ) : G) =
        QuotientGroup.mk (α⁻¹ * c'.out.out * α) := by
      rw [hγ]
      change QuotientGroup.mk (α⁻¹ * c.out.out * α) = QuotientGroup.mk (α⁻¹ * c'.out.out * α)
      have hc'' : c' = c := hc'
      rw [hc'']
    have hZ_rel : (γ⁻¹ * c'.out.out * γ)⁻¹ * (α⁻¹ * c'.out.out * α) ∈ Z := QuotientGroup.eq.mp hγ'
    have h1 := (D.instNormal_centerUnitsIn K₀).conj_mem _ (Z.inv_mem hZ_rel) (c'.out.out * α)
    rwa [show (c'.out.out * α) * ((γ⁻¹ * c'.out.out * γ)⁻¹ * (α⁻¹ * c'.out.out * α))⁻¹ *
        (c'.out.out * α)⁻¹ = (α * γ⁻¹) * c'.out.out * (α * γ⁻¹)⁻¹ * c'.out.out⁻¹ by group] at h1
  have hmk_eq : ∀ (c₁ : ConjClasses G) (h₁ : c₁ = c) (γ₁ : D.Carrierˣ)
      (ht₁ : α * γ₁⁻¹ ∈ quatProjCentralizer D K₀ c₁.out.out),
      (⟨c₁, Quotient.mk (quatEllDoubleCosetSetoid D K₀ c₁.out.out) (D.diagEmb γ₁ * q.out)⟩ :
        Σ c0 : ConjClasses G, Quotient (quatEllDoubleCosetSetoid D K₀ c0.out.out)) = ⟨c, p⟩ := by
    intro c₁ h₁ γ₁ ht₁
    subst h₁
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine (Quotient.sound (s := quatEllDoubleCosetSetoid D K₀ c₁.out.out)
      ⟨⟨α * γ₁⁻¹, ht₁⟩, u, ?_⟩).trans (Quotient.out_eq p)
    calc p.out = D.diagEmb α * q.out * (u : D.QuatAdelic) := hα
      _ = D.diagEmb (α * γ₁⁻¹) * (D.diagEmb γ₁ * q.out) * (u : D.QuatAdelic) := by
        rw [map_mul, map_inv]; group
  exact hmk_eq c' hc' γ ht_mem

lemma neatToPair_right_inv (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (z : Σ c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀),
      Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out)) :
    neatToPair D K₀ (neatFromPair D K₀ z) = z := by
  rcases z with ⟨c, p⟩
  dsimp only [neatToPair, neatFromPair]
  exact neatToPair_right_inv_aux D K₀ c p _ _
    (quatDoubleCoset_eq_exists (D := D) (K := K₀) p.out).choose_spec.choose_spec _
    (quatConjRep_exists D K₀ _ _ rfl).choose_spec

def neatOrbitEquiv (D : QuatAlg F) (K₀ : Subgroup D.QuatAdelic)
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) :
    (QuatDoubleCoset D K₀ × (D.Carrierˣ ⧸ D.centerUnitsIn K₀)) ≃
      (Σ c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀),
        Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out)) :=
  ⟨neatToPair D K₀, neatFromPair D K₀, neatToPair_left_inv D K₀ hneat, neatToPair_right_inv D K₀⟩


end Lib.HilbertGalois
