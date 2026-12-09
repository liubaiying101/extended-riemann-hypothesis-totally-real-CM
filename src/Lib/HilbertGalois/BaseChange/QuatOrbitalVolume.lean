module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Lib.HilbertGalois.BaseChange.QuatMinkowskiCover
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux2
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux3
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux4
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Adelic centralizers, reference subgroups, and global volume equality

Defines `quatTwistedCentAdelic`, `quatGlobalRefSubgroupF`, `quatOrbitalVol`, and proves the
abelian volume-ratio identity, finiteness of `H \ A / T₀`, and `baseChangeAdelic` isomorphism.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalVolume

variable {F L : Type} [Field F] [NumberField F]

/-- Adelic `τ`-twisted centralizer `{t ∈ Dˣ(𝔸_F^f) | t⁻¹ δ τ(t) = δ}` of `δ ∈ Dˣ`. -/
def quatTwistedCentAdelic (D : QuatAlg F) (τ : D.QuatAdelic →* D.QuatAdelic) (δ : D.Carrierˣ) :
    Subgroup D.QuatAdelic where
  carrier := {t | t⁻¹ * D.diagEmb δ * τ t = D.diagEmb δ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ * D.diagEmb δ * τ (a * b) = D.diagEmb δ
    rw [map_mul, show (a * b)⁻¹ * D.diagEmb δ * (τ a * τ b) =
      b⁻¹ * (a⁻¹ * D.diagEmb δ * τ a) * τ b by group, ha, hb]
  inv_mem' {a} ha := by
    change a⁻¹⁻¹ * D.diagEmb δ * τ a⁻¹ = D.diagEmb δ
    rw [inv_inv, map_inv]
    calc a * D.diagEmb δ * (τ a)⁻¹ = a * (a⁻¹ * D.diagEmb δ * τ a) * (τ a)⁻¹ := by rw [ha]
      _ = D.diagEmb δ := by group

/-- Global reference subgroup `T₀ = ∏'_u locCompactModCenter γ_u` in the adelic centralizer. -/
def quatGlobalRefSubgroupF (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (γ : D.Carrierˣ) : Subgroup D.QuatAdelic where
  carrier := {t | t ∈ quatTwistedCentAdelic D (MonoidHom.id _) γ ∧ ∀ u : New.FinPlace F,
    Units.map (φ u).toMonoidHom (D.evalAt u t) ∈
      locCompactModCenter (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)))}
  one_mem' := ⟨one_mem _, fun _ ↦ by simp⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun u ↦ by
    rw [map_mul, map_mul]; exact mul_mem (ha.2 u) (hb.2 u)⟩
  inv_mem' ha := ⟨inv_mem ha.1, fun u ↦ by
    rw [map_inv, map_inv]; exact inv_mem (ha.2 u)⟩

/-- Global volume factor `|H_γ \ H_γ(𝔸_F^f) / T₀| / |(H_γ ∩ T₀) / Fˣ|` for regular `γ ∈ Dˣ`. -/
def quatOrbitalVol (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (γ : D.Carrierˣ) : ℂ :=
  let A := quatTwistedCentAdelic D (MonoidHom.id _) γ
  let H := ((globalTwistedCent D (MonoidHom.id _) γ).map D.diagEmb).subgroupOf A
  let T₀ := (quatGlobalRefSubgroupF D φ γ).subgroupOf A
  let Z := ((quatCenterSubgroup D).map D.diagEmb).subgroupOf A
  (Nat.card (DoubleCoset.Quotient (H : Set A) (T₀ : Set A)) : ℂ) / (Z.relIndex (H ⊓ T₀) : ℂ)

private lemma subgroup_sup_eq_mul {A : Type*} [Group A] (hcomm : ∀ a b : A, a * b = b * a)
    (H K : Subgroup A) {x : A} (hx : x ∈ H ⊔ K) : ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  let P : Subgroup A :=
    { carrier := {y | ∃ a ∈ H, ∃ b ∈ K, y = a * b}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, H.mul_mem ha₁ ha₂, b₁ * b₂, K.mul_mem hb₁ hb₂, by
          rw [mul_assoc, ← mul_assoc b₁ a₂ b₂, hcomm b₁ a₂, mul_assoc a₂ b₁ b₂, ← mul_assoc]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, by rw [mul_inv_rev, hcomm b⁻¹ a⁻¹]⟩ }
  exact (sup_le (fun a ha ↦ ⟨a, ha, 1, K.one_mem, (mul_one a).symm⟩)
    (fun b hb ↦ ⟨1, H.one_mem, b, hb, (one_mul b).symm⟩) : H ⊔ K ≤ P) hx

/-- **Abelian index-ratio identity**: `|H\A/S| / |(H∩S)/Z_H| = ([T₀:S∩T₀]/[S:S∩T₀]) * vol`. -/
theorem abelian_doubleCoset_volume_ratio {A : Type*} [Group A] (hcomm : ∀ a b : A, a * b = b * a)
    (H T₀ S Z_H : Subgroup A) (hZ : Z_H ≤ H ⊓ T₀ ⊓ S)
    (hfin : Finite (DoubleCoset.Quotient (H : Set A) (T₀ : Set A)))
    (hZpos : 0 < Z_H.relIndex (H ⊓ T₀)) (hTS : 0 < T₀.relIndex S) (hST : 0 < S.relIndex T₀) :
    (Nat.card (DoubleCoset.Quotient (H : Set A) (S : Set A)) : ℂ) / (Z_H.relIndex (H ⊓ S) : ℂ) =
      ((T₀.relIndex S : ℂ)⁻¹ * (S.relIndex T₀ : ℂ)) *
        ((Nat.card (DoubleCoset.Quotient (H : Set A) (T₀ : Set A)) : ℂ) /
          (Z_H.relIndex (H ⊓ T₀) : ℂ)) := by
  have _ := hfin; have _ := hST
  have hnorm : ∀ K : Subgroup A, K.Normal := fun K ↦ ⟨fun _ hn g ↦ by simpa [hcomm] using hn⟩
  have hdc (K : Subgroup A) : Nat.card (DoubleCoset.Quotient (H : Set A) (K : Set A)) = (H ⊔ K).index := by
    rw [Subgroup.index_eq_card]
    refine Nat.card_congr (Quotient.congr (Equiv.refl A) fun x y ↦ ?_)
    dsimp only [Equiv.refl_apply]
    rw [DoubleCoset.rel_iff, QuotientGroup.leftRel_apply]
    exact ⟨fun ⟨a, ha, b, hb, hy⟩ ↦ by
        rw [hy, hcomm a x, mul_assoc x a b, inv_mul_cancel_left]
        exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb),
      fun hxy ↦ by
        obtain ⟨a, ha, b, hb, h⟩ := subgroup_sup_eq_mul hcomm H K hxy
        exact ⟨a, ha, b, hb, by calc y = x * (x⁻¹ * y) := by group
          _ = x * (a * b) := by rw [h]
          _ = a * x * b := by rw [← mul_assoc, hcomm x a]⟩⟩
  set U : Subgroup A := T₀ ⊓ S
  have hrel (X : Subgroup A) (hUX : U ≤ X) :
      (H ⊓ U).relIndex (H ⊓ X) * (H ⊔ U).relIndex (H ⊔ X) = U.relIndex X := by
    have hmod : (H ⊔ U) ⊓ X = (H ⊓ X) ⊔ U := le_antisymm (fun z ⟨hzHU, hzX⟩ ↦ by
      obtain ⟨h, hh, u, hu, rfl⟩ := subgroup_sup_eq_mul hcomm H U hzHU
      exact mul_mem (Subgroup.mem_sup_left ⟨hh, by simpa [mul_assoc] using X.mul_mem hzX (X.inv_mem (hUX hu))⟩)
        (Subgroup.mem_sup_right hu))
      (sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right) (le_inf le_sup_right hUX))
    have h1 : (H ⊔ U).relIndex (H ⊔ X) = ((H ⊔ U) ⊓ X).relIndex X := by
      have : (H ⊔ U).Normal := hnorm _
      rw [show H ⊔ X = (H ⊔ U) ⊔ X from le_antisymm (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        (sup_le (sup_le le_sup_left (hUX.trans le_sup_right)) le_sup_right), Subgroup.relIndex_sup_left, Subgroup.inf_relIndex_right]
    have h2 : (H ⊓ U).relIndex (H ⊓ X) = U.relIndex ((H ⊔ U) ⊓ X) := by
      have : U.Normal := hnorm _
      rw [hmod, Subgroup.relIndex_sup_right, show H ⊓ U = U ⊓ (H ⊓ X) from le_antisymm
        (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans hUX))) (le_inf (inf_le_right.trans inf_le_left) inf_le_left),
        Subgroup.inf_relIndex_right]
    rw [h1, h2]
    exact Subgroup.relIndex_mul_relIndex (H := U) (K := (H ⊔ U) ⊓ X) (L := X) (le_inf le_sup_right hUX) inf_le_right
  have hT_eq := (hrel T₀ inf_le_left).trans (Subgroup.inf_relIndex_left T₀ S)
  have hS_eq := (hrel S inf_le_right).trans (Subgroup.inf_relIndex_right T₀ S)
  have hZT := Subgroup.relIndex_mul_relIndex (H := Z_H) (K := H ⊓ U) (L := H ⊓ T₀)
    (le_inf (hZ.trans (inf_le_left.trans inf_le_left)) (le_inf (hZ.trans (inf_le_left.trans inf_le_right)) (hZ.trans inf_le_right)))
    (inf_le_inf_left H inf_le_left)
  have hZS := Subgroup.relIndex_mul_relIndex (H := Z_H) (K := H ⊓ U) (L := H ⊓ S)
    (le_inf (hZ.trans (inf_le_left.trans inf_le_left)) (le_inf (hZ.trans (inf_le_left.trans inf_le_right)) (hZ.trans inf_le_right)))
    (inf_le_inf_left H inf_le_right)
  have hidxT := Subgroup.relIndex_mul_index (sup_le_sup_left (inf_le_left : U ≤ T₀) H)
  have hidxS := Subgroup.relIndex_mul_index (sup_le_sup_left (inf_le_right : U ≤ S) H)
  have hnat : S.relIndex T₀ * (H ⊔ T₀).index * Z_H.relIndex (H ⊓ S) =
      T₀.relIndex S * (H ⊔ S).index * Z_H.relIndex (H ⊓ T₀) := by
    calc S.relIndex T₀ * (H ⊔ T₀).index * Z_H.relIndex (H ⊓ S)
        = (H ⊓ U).relIndex (H ⊓ T₀) * ((H ⊔ U).relIndex (H ⊔ T₀) * (H ⊔ T₀).index) *
            (Z_H.relIndex (H ⊓ U) * (H ⊓ U).relIndex (H ⊓ S)) := by rw [← hT_eq, ← hZS]; ring
      _ = (Z_H.relIndex (H ⊓ U) * (H ⊓ U).relIndex (H ⊓ T₀)) * (H ⊔ U).index * (H ⊓ U).relIndex (H ⊓ S) := by rw [hidxT]; ring
      _ = Z_H.relIndex (H ⊓ T₀) * ((H ⊔ U).relIndex (H ⊔ S) * (H ⊔ S).index) * (H ⊓ U).relIndex (H ⊓ S) := by rw [hZT, hidxS]
      _ = T₀.relIndex S * (H ⊔ S).index * Z_H.relIndex (H ⊓ T₀) := by rw [← hS_eq]; ring
  have hZS_pos : 0 < Z_H.relIndex (H ⊓ S) := by
    rw [← hZS]; exact Nat.mul_pos (Nat.pos_of_ne_zero fun h0 ↦ hZpos.ne' (by rw [← hZT, h0, zero_mul]))
      (Nat.pos_of_ne_zero fun h0 ↦ hTS.ne' (by rw [← hS_eq, h0, zero_mul]))
  rw [hdc S, hdc T₀]
  have hcast := congrArg (Nat.cast (R := ℂ)) hnat; push_cast at hcast
  field_simp [Nat.cast_ne_zero.mpr hTS.ne', Nat.cast_ne_zero.mpr hZS_pos.ne', Nat.cast_ne_zero.mpr hZpos.ne']
  linear_combination -hcast

/-- For totally definite `D`, open `K ≤ adelicOrderUnits 𝒪`, and regular `γ ∈ Dˣ`,
`H_γ \ A_γ / T₀` is finite and `|(H_γ ∩ T₀) / Fˣ| > 0`. -/
theorem finite_centralizer_classSet [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) :
    let A := quatTwistedCentAdelic D (MonoidHom.id _) γ
    let H := ((globalTwistedCent D (MonoidHom.id _) γ).map D.diagEmb).subgroupOf A
    let T₀ := (quatGlobalRefSubgroupF D φ γ).subgroupOf A
    let Z := ((quatCenterSubgroup D).map D.diagEmb).subgroupOf A
    Finite (DoubleCoset.Quotient (H : Set A) (T₀ : Set A)) ∧ 0 < Z.relIndex (H ⊓ T₀) := by
  classical
  intro A H T₀ Z
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  let : T2Space D.AdelicRing := t2Space_quatAdelicRing D
  have hK_sub : K.subgroupOf A ≤ T₀ := fun k hk ↦ ⟨k.2, fun u ↦ by
    have hcent : Units.map (φ u).toMonoidHom (D.evalAt u k.1) ∈
        locCentralizer (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
      have hkA := congrArg (fun z ↦ Units.map (φ u).toMonoidHom (D.evalAt u z)) k.2
      change (Units.map (φ u).toMonoidHom (D.evalAt u k.1))⁻¹ *
        Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)) *
        Units.map (φ u).toMonoidHom (D.evalAt u k.1) =
        Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))
      simpa only [MonoidHom.id_apply, map_mul, map_inv] using hkA
    have htd := volumeAux_localOrder_trace_det (D.evalAt u k.1) (hK_le hk u).1
      (by simpa [map_inv] using (hK_le hk u).2) (φ u)
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨hcent, htd.1, htd.2⟩)⟩
  refine ⟨?_, volumeAux_pos_relIndex_Z_inf D hD φ γ hreg A T₀ (fun _ ht ↦ ht.2)⟩
  obtain ⟨C, hC, hcov⟩ := quat_exists_compact_cover D hD
  let C' : Set D.QuatAdelic := (fun c : D.QuatAdelic ↦ c * D.diagEmb γ * c⁻¹) '' C
  have hC' : IsCompact C' := hC.image ((continuous_id.mul continuous_const).mul continuous_inv)
  have h_coord : ∀ f : D.AdelicRing → New.𝔸f F, Continuous f → IsCompact ((fun u : D.QuatAdelic ↦ f u.val) '' C') :=
    fun f hf ↦ hC'.image (hf.comp Units.continuous_val)
  let e := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  have h0 : Continuous e := continuous_induced_dom
  have hU' : IsCompact (((fun u : D.QuatAdelic ↦ u.val.re) '' C') ∪ ((fun u : D.QuatAdelic ↦ u.val.imI) '' C') ∪
      ((fun u : D.QuatAdelic ↦ u.val.imJ) '' C') ∪ ((fun u : D.QuatAdelic ↦ u.val.imK) '' C')) :=
    (((h_coord _ ((continuous_apply 0).comp h0)).union (h_coord _ ((continuous_apply 1).comp h0))).union
      (h_coord _ ((continuous_apply 2).comp h0))).union (h_coord _ ((continuous_apply 3).comp h0))
  obtain ⟨N, hN, hN_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F hU' (New.isOpen_Ô.mem_nhds (New.Ô F).zero_mem)
  obtain ⟨B, _, hB⟩ := volumeAux_definite_nrd_bound D hD (D.nrd γ.val)
  let Δ : Set D.Carrierˣ := {δ' | (∃ δ : D.Carrierˣ, δ' = δ⁻¹ * γ * δ) ∧ D.diagEmb δ' ∈ C'}
  have hΔ_fin : Δ.Finite := by
    let S_fin : Set F := {y : F | IsIntegral ℤ y ∧ ∀ ψ : F →+* ℂ, ‖ψ y‖ ≤ (N : ℝ) * B}
    have hS_fin : S_fin.Finite := Embeddings.finite_of_norm_le F ℂ ((N : ℝ) * B)
    let g_emb : F × F × F × F → D.Carrier := fun q ↦ ⟨q.1 / N, q.2.1 / N, q.2.2.1 / N, q.2.2.2 / N⟩
    have hsub : Units.val '' Δ ⊆ g_emb '' (S_fin ×ˢ S_fin ×ˢ S_fin ×ˢ S_fin) := by
      rintro _ ⟨δ', ⟨⟨δ, rfl⟩, hδ'C⟩, rfl⟩
      have hnrd : D.nrd (δ⁻¹ * γ * δ).val = D.nrd γ.val := by
        have hdn0 : D.nrd δ.val ≠ 0 := (δ.isUnit.map D.nrd.toMonoidHom).ne_zero
        have hdi : D.nrd (δ⁻¹).val = (D.nrd δ.val)⁻¹ :=
          (mul_eq_one_iff_eq_inv₀ hdn0).mp
            (by rw [← D.nrd.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, D.nrd.map_one])
        rw [Units.val_mul, Units.val_mul, D.nrd.map_mul, D.nrd.map_mul, hdi, mul_right_comm,
          inv_mul_cancel₀ hdn0, one_mul]
      have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hmem_S (x : F) (hx_ad : (N : New.𝔸f F) * algebraMap F (New.𝔸f F) x ∈ New.Ô F)
          (hx_bd : ∀ ψ : F →+* ℂ, ‖ψ x‖ ≤ B) : (N : F) * x ∈ S_fin := by
        refine ⟨New.algebraMap_mem_Ô.mp (by simpa [map_mul, map_natCast] using hx_ad), fun ψ ↦ ?_⟩
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hx_bd ψ) (Nat.cast_nonneg N)
      refine ⟨(_, _, _, _), ⟨
        hmem_S _ (hN_mem _ (Or.inl (Or.inl (Or.inl ⟨_, hδ'C, rfl⟩)))) (fun ψ ↦ (hB _ hnrd ψ).1),
        hmem_S _ (hN_mem _ (Or.inl (Or.inl (Or.inr ⟨_, hδ'C, rfl⟩)))) (fun ψ ↦ (hB _ hnrd ψ).2.1),
        hmem_S _ (hN_mem _ (Or.inl (Or.inr ⟨_, hδ'C, rfl⟩))) (fun ψ ↦ (hB _ hnrd ψ).2.2.1),
        hmem_S _ (hN_mem _ (Or.inr ⟨_, hδ'C, rfl⟩)) (fun ψ ↦ (hB _ hnrd ψ).2.2.2)⟩, ?_⟩
      ext <;> simp [g_emb, mul_div_cancel_left₀ _ hN0]
    exact ((hS_fin.prod (hS_fin.prod (hS_fin.prod hS_fin))).image g_emb |>.subset hsub).of_finite_image
      Units.val_injective.injOn
  let : Finite Δ := hΔ_fin.to_subtype
  let δ₀ : Δ → D.Carrierˣ := fun x ↦ x.2.1.choose
  have hδ₀ (x : Δ) : (δ₀ x)⁻¹ * γ * δ₀ x = x.1 := x.2.1.choose_spec.symm
  let C_A : Set D.QuatAdelic := (⋃ x : Δ, (fun c ↦ D.diagEmb (δ₀ x) * c) '' C) ∩ (A : Set D.QuatAdelic)
  have hA_closed : IsClosed (A : Set D.QuatAdelic) := by
    have : (A : Set D.QuatAdelic) = (fun t : D.QuatAdelic ↦ t⁻¹ * D.diagEmb γ * t) ⁻¹' {D.diagEmb γ} := by
      ext t; simp [A, quatTwistedCentAdelic]
    rw [this]
    exact isClosed_singleton.preimage ((continuous_inv.mul continuous_const).mul continuous_id)
  have hC_A : IsCompact C_A :=
    (isCompact_iUnion fun x : Δ ↦ hC.image (continuous_const.mul continuous_id)).inter_right hA_closed
  have hcov_open : C_A ⊆ ⋃ c ∈ C_A, (fun x : D.QuatAdelic ↦ c⁻¹ * x) ⁻¹' (K : Set D.QuatAdelic) :=
    fun c hc ↦ Set.mem_biUnion hc (by simp [K.one_mem])
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hC_A.elim_finite_subcover_image
    (fun c _ ↦ hK_open.preimage (continuous_const.mul continuous_id)) hcov_open
  let : Finite s := hs_fin.to_subtype
  refine Finite.of_surjective (fun c : s ↦ DoubleCoset.mk H T₀
    ⟨c.1, (hs_sub c.2).2⟩) fun q ↦ ?_
  obtain ⟨δ, c', hc'C, hq_eq⟩ := hcov q.out.1
  have hδ'_mem : δ⁻¹ * γ * δ ∈ Δ := ⟨⟨δ, rfl⟩, ⟨c', hc'C, by
    have hqA := q.out.2
    change (q.out.1)⁻¹ * D.diagEmb γ * q.out.1 = D.diagEmb γ at hqA
    rw [hq_eq] at hqA
    calc c' * D.diagEmb γ * c'⁻¹
        = c' * ((D.diagEmb δ * c')⁻¹ * D.diagEmb γ * (D.diagEmb δ * c')) * c'⁻¹ := by rw [hqA]
      _ = D.diagEmb (δ⁻¹ * γ * δ) := by simp only [map_mul, map_inv]; group⟩⟩
  let x_Δ : Δ := ⟨δ⁻¹ * γ * δ, hδ'_mem⟩
  let h : D.Carrierˣ := δ * (δ₀ x_Δ)⁻¹
  have hh : h ∈ globalTwistedCent D (MonoidHom.id _) γ := by
    change h⁻¹ * γ * h = γ
    dsimp only [h]
    calc (δ * (δ₀ x_Δ)⁻¹)⁻¹ * γ * (δ * (δ₀ x_Δ)⁻¹)
        = δ₀ x_Δ * (δ⁻¹ * γ * δ) * (δ₀ x_Δ)⁻¹ := by group
      _ = δ₀ x_Δ * ((δ₀ x_Δ)⁻¹ * γ * δ₀ x_Δ) * (δ₀ x_Δ)⁻¹ := by rw [hδ₀ x_Δ]
      _ = γ := by group
  have hhA : D.diagEmb h ∈ A := by
    have hh' : h⁻¹ * γ * h = γ := hh
    change (D.diagEmb h)⁻¹ * D.diagEmb γ * D.diagEmb h = D.diagEmb γ
    rw [← map_inv, ← map_mul, ← map_mul, hh']
  have hca : (D.diagEmb h)⁻¹ * q.out.1 ∈ C_A := by
    have heq : (D.diagEmb h)⁻¹ * q.out.1 = D.diagEmb (δ₀ x_Δ) * c' := by
      rw [hq_eq]; simp only [h, mul_inv_rev, inv_inv, map_mul, map_inv]; group
    refine ⟨?_, A.mul_mem (A.inv_mem hhA) q.out.2⟩
    rw [heq]; exact Set.mem_iUnion.mpr ⟨x_Δ, c', hc'C, rfl⟩
  obtain ⟨c, hc_mem, hc_cov⟩ := Set.mem_iUnion₂.mp (hs_cov hca)
  refine ⟨⟨c, hc_mem⟩, ?_⟩
  rw [← DoubleCoset.out_eq' q]
  have hk_A : (⟨c, (hs_sub hc_mem).2⟩⁻¹ * (⟨D.diagEmb h, hhA⟩⁻¹ * q.out) : A) ∈ K.subgroupOf A := by
    simpa [Subgroup.mem_subgroupOf] using hc_cov
  exact (DoubleCoset.eq (H := H) (K := T₀)).mpr
    ⟨⟨D.diagEmb h, hhA⟩, ⟨h, hh, rfl⟩, _, hK_sub hk_A, by group⟩

/-- For regular `γ ∈ Dˣ` and `N_σ(δ) = γ`, `A_F` is abelian and `baseChangeAdelic` maps
`(A_F, H_F, Z_F)` injectively and onto `(A_L, H_L, Z_L)`. -/
theorem centralizer_adelic_comm_and_baseChange_iso [NumberField.IsTotallyReal F]
    [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
    (D : QuatAlg F) (hD : D.IsDefiniteQuat) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ : (baseChangeQuat D L).Carrierˣ)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    let A_F := quatTwistedCentAdelic D (MonoidHom.id _) γ
    let A_L := quatTwistedCentAdelic (baseChangeQuat D L) (galoisAdelic D σ).toMonoidHom δ
    (∀ a ∈ A_F, ∀ b ∈ A_F, a * b = b * a) ∧
    Function.Injective (baseChangeAdelic D L) ∧
    A_F.map (baseChangeAdelic D L) = A_L ∧
    ((globalTwistedCent D (MonoidHom.id _) γ).map D.diagEmb).map (baseChangeAdelic D L) =
      (globalTwistedCent (baseChangeQuat D L) (galoisCarrier D σ) δ).map
        (baseChangeQuat D L).diagEmb ∧
    ((quatCenterSubgroup D).map D.diagEmb).map (baseChangeAdelic D L) =
      (globalTwistedCent (baseChangeQuat D L) (galoisCarrier D σ) δ ⊓
        quatCenterSubgroup (baseChangeQuat D L)).map (baseChangeQuat D L).diagEmb :=
  volumeAux_centralizer_adelic_comm_and_baseChange_iso D hD hp hdeg σ hσ_ord γ hreg δ hnorm
    (quatTwistedCentAdelic D (MonoidHom.id _) γ) (fun _ ↦ Iff.rfl)
    (quatTwistedCentAdelic (baseChangeQuat D L) (galoisAdelic D σ).toMonoidHom δ) (fun _ ↦ Iff.rfl)

end OrbitalVolume
end Lib.HilbertGalois.BaseChange
