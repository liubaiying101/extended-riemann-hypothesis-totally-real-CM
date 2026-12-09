module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP01
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
  WithZeroTopology
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCS

variable (F : Type) [Field F] [NumberField F]

def splitOrbZ {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    Subgroup (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) where
  carrier := {p | p.1 * γ₁ * p.2⁻¹ = γ₁ ∧ p.2 * γ₂ * p.1⁻¹ = γ₂}
  one_mem' := by simp
  mul_mem' {a b} ha hb :=
    ⟨by calc a.1 * b.1 * γ₁ * (a.2 * b.2)⁻¹ = a.1 * (b.1 * γ₁ * b.2⁻¹) * a.2⁻¹ := by group
          _ = a.1 * γ₁ * a.2⁻¹ := by rw [hb.1]
          _ = γ₁ := ha.1,
     by calc a.2 * b.2 * γ₂ * (a.1 * b.1)⁻¹ = a.2 * (b.2 * γ₂ * b.1⁻¹) * a.1⁻¹ := by group
          _ = a.2 * γ₂ * a.1⁻¹ := by rw [hb.2]
          _ = γ₂ := ha.2⟩
  inv_mem' {a} ha :=
    ⟨by calc a.1⁻¹ * γ₁ * (a.2⁻¹)⁻¹ = a.1⁻¹ * (a.1 * γ₁ * a.2⁻¹) * a.2 := by rw [inv_inv, ha.1]
          _ = γ₁ := by group,
     by calc a.2⁻¹ * γ₂ * (a.1⁻¹)⁻¹ = a.2⁻¹ * (a.2 * γ₂ * a.1⁻¹) * a.1 := by rw [inv_inv, ha.2]
          _ = γ₂ := by group⟩

def splitOrbH₁ {v : New.FinPlace F} (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) : Subgroup (GL (Fin 2) (New.LocField v)) :=
  Subgroup.centralizer {γ₁ * γ₂} ⊓ K_v.map (MulAut.conj g₁).toMonoidHom

def splitOrbH₂ {v : New.FinPlace F} (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (γ₁ γ₂ g₁ r : GL (Fin 2) (New.LocField v)) : Subgroup (GL (Fin 2) (New.LocField v)) :=
  splitOrbH₁ F K_v γ₁ γ₂ g₁ ⊓ K_v.map (MulAut.conj (g₁ * r)).toMonoidHom

def splitOrbAct {v : New.FinPlace F} (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) :
    splitOrbH₁ F K_v γ₁ γ₂ g₁ →* GL (Fin 2) (New.LocField v) :=
  (MulAut.conj g₁⁻¹).toMonoidHom.comp (splitOrbH₁ F K_v γ₁ γ₂ g₁).subtype

abbrev splitOrbInstAct {v : New.FinPlace F} (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) :
    MulAction (splitOrbH₁ F K_v γ₁ γ₂ g₁) (GL (Fin 2) (New.LocField v) ⧸ K_v) :=
  MulAction.compHom (GL (Fin 2) (New.LocField v) ⧸ K_v) (splitOrbAct F K_v γ₁ γ₂ g₁)

abbrev SplitOrbitQ {v : New.FinPlace F} (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) :=
  Quotient (@MulAction.orbitRel (splitOrbH₁ F K_v γ₁ γ₂ g₁)
    (GL (Fin 2) (New.LocField v) ⧸ K_v) _ (splitOrbInstAct F K_v γ₁ γ₂ g₁))

lemma splitOrb_pi_mem {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    {p : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)}
    (hp : p ∈ splitOrbZ F γ₁ γ₂) :
    p.1 ∈ Subgroup.centralizer {γ₁ * γ₂} ∧ (p.1, γ₁⁻¹ * p.1 * γ₁) = p := by
  have hp2 : p.2 = γ₁⁻¹ * p.1 * γ₁ := by
    calc p.2 = γ₁⁻¹ * (p.1 * γ₁ * p.2⁻¹) * p.2 := by rw [hp.1]; group
      _ = γ₁⁻¹ * p.1 * γ₁ := by group
  refine ⟨Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_, Prod.ext rfl hp2.symm⟩
  obtain rfl := Set.mem_singleton_iff.mp hz
  calc (γ₁ * γ₂) * p.1 = (p.1 * γ₁ * p.2⁻¹) * (p.2 * γ₂ * p.1⁻¹) * p.1 := by rw [hp.1, hp.2]
    _ = p.1 * (γ₁ * γ₂) := by group

lemma splitOrb_iota_mem {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    {t : GL (Fin 2) (New.LocField v)} (ht : t ∈ Subgroup.centralizer {γ₁ * γ₂}) :
    (t, γ₁⁻¹ * t * γ₁) ∈ splitOrbZ F γ₁ γ₂ := by
  have ht' : (γ₁ * γ₂) * t = t * (γ₁ * γ₂) := Subgroup.mem_centralizer_iff.mp ht (γ₁ * γ₂) rfl
  refine ⟨by group, ?_⟩
  calc (γ₁⁻¹ * t * γ₁) * γ₂ * t⁻¹ = γ₁⁻¹ * (t * (γ₁ * γ₂)) * t⁻¹ := by group
    _ = γ₁⁻¹ * ((γ₁ * γ₂) * t) * t⁻¹ := by rw [← ht']
    _ = γ₂ := by group

lemma splitOrb_H1_compact {v : New.FinPlace F}
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_comp : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) :
    IsCompact ((splitOrbH₁ F K_v γ₁ γ₂ g₁ : Subgroup (GL (Fin 2) (New.LocField v))) :
      Set (GL (Fin 2) (New.LocField v))) := by
  have hZ_cl : IsClosed (Subgroup.centralizer ({γ₁ * γ₂} : Set (GL (Fin 2) (New.LocField v))) :
      Set (GL (Fin 2) (New.LocField v))) := by
    have heq : (Subgroup.centralizer ({γ₁ * γ₂} : Set (GL (Fin 2) (New.LocField v))) :
        Set (GL (Fin 2) (New.LocField v))) = {t | (γ₁ * γ₂) * t = t * (γ₁ * γ₂)} := by
      ext t; simp [Subgroup.mem_centralizer_iff]
    rw [heq]; exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hKc : IsCompact ((K_v.map (MulAut.conj g₁).toMonoidHom : Subgroup _) :
      Set (GL (Fin 2) (New.LocField v))) := by
    rw [Subgroup.coe_map]
    exact hK_comp.image (f := (MulAut.conj g₁).toMonoidHom)
      ((continuous_const.mul continuous_id).mul continuous_const)
  exact IsCompact.of_isClosed_subset hKc (hZ_cl.inter hKc.isClosed) (fun _ h ↦ h.2)

lemma splitOrb_commensIndex_eq {v : New.FinPlace F}
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_comp : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (γ₁ γ₂ g₁ g₂ : GL (Fin 2) (New.LocField v)) :
    commensIndex (maxCompactSubgroup (splitOrbZ F γ₁ γ₂))
        (splitOrbZ F γ₁ γ₂ ⊓ (K_v.prod K_v).map (MulAut.conj (g₁, g₂)).toMonoidHom) =
      commensIndex (maxCompactSubgroup (Subgroup.centralizer {γ₁ * γ₂}))
          (splitOrbH₁ F K_v γ₁ γ₂ g₁) *
        (Nat.card (splitOrbH₁ F K_v γ₁ γ₂ g₁ ⧸
          (splitOrbH₂ F K_v γ₁ γ₂ g₁ (g₁⁻¹ * γ₁ * g₂)).subgroupOf
            (splitOrbH₁ F K_v γ₁ γ₂ g₁)) : ℂ) := by
  let G := GL (Fin 2) (New.LocField v)
  let Z_split := splitOrbZ F γ₁ γ₂
  let Z_prod : Subgroup G := Subgroup.centralizer {γ₁ * γ₂}
  let π : G × G →* G := MonoidHom.fst G G
  let ι : G →* G × G := MonoidHom.prod (MonoidHom.id G) (MulAut.conj γ₁⁻¹).toMonoidHom
  have hmax_map : (maxCompactSubgroup Z_split).map π = maxCompactSubgroup Z_prod :=
    maxCompactSubgroup_map_eq π ι continuous_fst
      (continuous_id.prodMk ((continuous_const.mul continuous_id).mul continuous_const))
      Z_split Z_prod (fun _ hp ↦ splitOrb_pi_mem F γ₁ γ₂ hp)
      (fun _ ht ↦ ⟨splitOrb_iota_mem F γ₁ γ₂ ht, rfl⟩)
  have hH₁_le : splitOrbH₁ F K_v γ₁ γ₂ g₁ ≤ maxCompactSubgroup Z_prod :=
    le_maxCompactSubgroup inf_le_left (splitOrb_H1_compact F K_v hK_comp γ₁ γ₂ g₁)
  have hHsplit_map :
      (Z_split ⊓ (K_v.prod K_v).map (MulAut.conj (g₁, g₂)).toMonoidHom).map π =
        splitOrbH₂ F K_v γ₁ γ₂ g₁ (g₁⁻¹ * γ₁ * g₂) := by
    ext t
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_prod,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨p, ⟨hpZ, ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, hpu⟩⟩, rfl⟩
      have hp12 := splitOrb_pi_mem F γ₁ γ₂ hpZ
      have hp2 : p.2 = γ₁⁻¹ * p.1 * γ₁ := (congrArg Prod.snd hp12.2).symm
      have h1 : g₁ * u₁ * g₁⁻¹ = p.1 := congrArg Prod.fst hpu
      have h2 : g₂ * u₂ * g₂⁻¹ = p.2 := congrArg Prod.snd hpu
      refine ⟨⟨hp12.1, ⟨u₁, hu₁, h1⟩⟩, ⟨u₂, hu₂, ?_⟩⟩
      change (g₁ * (g₁⁻¹ * γ₁ * g₂)) * u₂ * (g₁ * (g₁⁻¹ * γ₁ * g₂))⁻¹ = p.1
      rw [show p.1 = γ₁ * p.2 * γ₁⁻¹ from by rw [hp2]; group, ← h2]; group
    · rintro ⟨⟨htZ, ⟨u₁, hu₁, hu₁_eq⟩⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩
      change (g₁ * (g₁⁻¹ * γ₁ * g₂)) * u₂ * (g₁ * (g₁⁻¹ * γ₁ * g₂))⁻¹ = t at hu₂_eq
      refine ⟨ι t, ⟨splitOrb_iota_mem F γ₁ γ₂ htZ, ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, Prod.ext hu₁_eq ?_⟩⟩, rfl⟩
      change g₂ * u₂ * g₂⁻¹ = γ₁⁻¹ * t * γ₁
      calc g₂ * u₂ * g₂⁻¹ = γ₁⁻¹ * ((g₁ * (g₁⁻¹ * γ₁ * g₂)) * u₂ * (g₁ * (g₁⁻¹ * γ₁ * g₂))⁻¹) * γ₁ := by group
        _ = γ₁⁻¹ * t * γ₁ := by rw [hu₂_eq]
  rw [commensIndex_map_of_invOn π ι (maxCompactSubgroup_le Z_split) inf_le_left
    (fun _ hp ↦ (splitOrb_pi_mem F γ₁ γ₂ hp).2), hmax_map, hHsplit_map]
  exact commensIndex_mul_index_of_le inf_le_left hH₁_le

lemma splitOrb_lhsVal_eq {v : New.FinPlace F}
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁ : (∀ u ∈ K_v, ∀ g, φ₁ (u * g) = φ₁ g) ∧ (∀ u ∈ K_v, ∀ g, φ₁ (g * u) = φ₁ g))
    (hφ₂ : (∀ u ∈ K_v, ∀ g, φ₂ (u * g) = φ₂ g) ∧ (∀ u ∈ K_v, ∀ g, φ₂ (g * u) = φ₂ g))
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (a b : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v))
    (hab : DoubleCoset.mk ↑(splitOrbZ F γ₁ γ₂) ↑(K_v.prod K_v) a =
      DoubleCoset.mk ↑(splitOrbZ F γ₁ γ₂) ↑(K_v.prod K_v) b) :
    commensIndex (maxCompactSubgroup (splitOrbZ F γ₁ γ₂))
        (splitOrbZ F γ₁ γ₂ ⊓ (K_v.prod K_v).map (MulAut.conj a).toMonoidHom) *
      (φ₁ (a.1⁻¹ * γ₁ * a.2) * φ₂ (a.2⁻¹ * γ₂ * a.1)) =
    commensIndex (maxCompactSubgroup (splitOrbZ F γ₁ γ₂))
        (splitOrbZ F γ₁ γ₂ ⊓ (K_v.prod K_v).map (MulAut.conj b).toMonoidHom) *
      (φ₁ (b.1⁻¹ * γ₁ * b.2) * φ₂ (b.2⁻¹ * γ₂ * b.1)) := by
  let Z_split := splitOrbZ F γ₁ γ₂
  let K_split := K_v.prod K_v
  obtain ⟨p, hp, u, hu, rfl⟩ := DoubleCoset.eq.mp hab
  have hKconj : K_split.map (MulAut.conj (p * a * u)).toMonoidHom =
      (K_split.map (MulAut.conj a).toMonoidHom).map (MulAut.conj p).toMonoidHom := by
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩; refine ⟨a * (u * w * u⁻¹) * a⁻¹, ⟨u * w * u⁻¹,
        K_split.mul_mem (K_split.mul_mem hu hw) (K_split.inv_mem hu), rfl⟩, by group⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨u⁻¹ * w * u,
        K_split.mul_mem (K_split.mul_mem (K_split.inv_mem hu) hw) hu, by group⟩
  have hZconj : (maxCompactSubgroup Z_split).map (MulAut.conj p).toMonoidHom =
      maxCompactSubgroup Z_split :=
    maxCompactSubgroup_map_eq _ (MulAut.conj p⁻¹).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const)
      ((continuous_const.mul continuous_id).mul continuous_const)
      Z_split Z_split
      (fun x hx ↦ ⟨Z_split.mul_mem (Z_split.mul_mem hp hx) (Z_split.inv_mem hp),
        by change p⁻¹ * (p * x * p⁻¹) * p = x; group⟩)
      (fun y hy ↦ ⟨Z_split.mul_mem (Z_split.mul_mem (Z_split.inv_mem hp) hy) hp,
        by change p * (p⁻¹ * y * p) * p⁻¹ = y; group⟩)
  have hinf_conj : (Z_split ⊓ K_split.map (MulAut.conj a).toMonoidHom).map (MulAut.conj p).toMonoidHom =
      Z_split ⊓ K_split.map (MulAut.conj (p * a * u)).toMonoidHom := by
    rw [hKconj]; ext x; simp only [Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · rintro ⟨w, ⟨hwZ, hwK⟩, rfl⟩
      exact ⟨Z_split.mul_mem (Z_split.mul_mem hp hwZ) (Z_split.inv_mem hp), w, hwK, rfl⟩
    · rintro ⟨hxZ, w, hwK, hwx⟩
      refine ⟨w, ⟨?_, hwK⟩, hwx⟩
      have hw_eq : w = p⁻¹ * x * p := by rw [← hwx]; group
      rw [hw_eq]; exact Z_split.mul_mem (Z_split.mul_mem (Z_split.inv_mem hp) hxZ) hp
  have hci : commensIndex (maxCompactSubgroup Z_split)
        (Z_split ⊓ K_split.map (MulAut.conj (p * a * u)).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z_split)
        (Z_split ⊓ K_split.map (MulAut.conj a).toMonoidHom) := by
    conv_lhs => rw [← hZconj, ← hinf_conj]
    exact (commensIndex_map_of_invOn (MulAut.conj p).toMonoidHom (MulAut.conj p⁻¹).toMonoidHom
      (A₁ := maxCompactSubgroup Z_split) (B₁ := Z_split ⊓ K_split.map (MulAut.conj a).toMonoidHom)
      (le_top : maxCompactSubgroup Z_split ≤ ⊤) (le_top : _ ≤ ⊤)
      (fun x _ ↦ by change p⁻¹ * (p * x * p⁻¹) * p = x; group)).symm
  have hp1 : p.1⁻¹ * γ₁ * p.2 = γ₁ := by
    calc p.1⁻¹ * γ₁ * p.2 = p.1⁻¹ * (p.1 * γ₁ * p.2⁻¹) * p.2 := by rw [hp.1]
      _ = γ₁ := by group
  have hp2 : p.2⁻¹ * γ₂ * p.1 = γ₂ := by
    calc p.2⁻¹ * γ₂ * p.1 = p.2⁻¹ * (p.2 * γ₂ * p.1⁻¹) * p.1 := by rw [hp.2]
      _ = γ₂ := by group
  have h1 : (p * a * u).1⁻¹ * γ₁ * (p * a * u).2 = u.1⁻¹ * (a.1⁻¹ * γ₁ * a.2) * u.2 := by
    calc (p.1 * a.1 * u.1)⁻¹ * γ₁ * (p.2 * a.2 * u.2)
        = u.1⁻¹ * (a.1⁻¹ * (p.1⁻¹ * γ₁ * p.2) * a.2) * u.2 := by group
      _ = u.1⁻¹ * (a.1⁻¹ * γ₁ * a.2) * u.2 := by rw [hp1]
  have h2 : (p * a * u).2⁻¹ * γ₂ * (p * a * u).1 = u.2⁻¹ * (a.2⁻¹ * γ₂ * a.1) * u.1 := by
    calc (p.2 * a.2 * u.2)⁻¹ * γ₂ * (p.1 * a.1 * u.1)
        = u.2⁻¹ * (a.2⁻¹ * (p.2⁻¹ * γ₂ * p.1) * a.1) * u.1 := by group
      _ = u.2⁻¹ * (a.2⁻¹ * γ₂ * a.1) * u.1 := by rw [hp2]
  rw [hci, h1, h2, hφ₁.2 _ hu.2, hφ₁.1 _ (K_v.inv_mem hu.1),
    hφ₂.2 _ hu.1, hφ₂.1 _ (K_v.inv_mem hu.2)]

lemma splitOrb_orbit_card {v : New.FinPlace F}
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) (r : GL (Fin 2) (New.LocField v) ⧸ K_v) :
    Nat.card (@MulAction.orbit (splitOrbH₁ F K_v γ₁ γ₂ g₁)
        (GL (Fin 2) (New.LocField v) ⧸ K_v) (splitOrbInstAct F K_v γ₁ γ₂ g₁).toSMul r) =
      Nat.card (splitOrbH₁ F K_v γ₁ γ₂ g₁ ⧸
        (splitOrbH₂ F K_v γ₁ γ₂ g₁ r.out).subgroupOf (splitOrbH₁ F K_v γ₁ γ₂ g₁)) := by
  have hstab : @MulAction.stabilizer (splitOrbH₁ F K_v γ₁ γ₂ g₁)
      (GL (Fin 2) (New.LocField v) ⧸ K_v) _ (splitOrbInstAct F K_v γ₁ γ₂ g₁) r =
      (splitOrbH₂ F K_v γ₁ γ₂ g₁ r.out).subgroupOf (splitOrbH₁ F K_v γ₁ γ₂ g₁) := by
    ext ⟨h, hh⟩
    simp only [@MulAction.mem_stabilizer_iff _ _ _ (splitOrbInstAct F K_v γ₁ γ₂ g₁),
      Subgroup.mem_subgroupOf, splitOrbH₂, Subgroup.mem_inf, hh, true_and, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change (g₁⁻¹ * h * g₁) • r = r ↔ _
    conv_lhs => rw [← QuotientGroup.out_eq' r]
    change QuotientGroup.mk (g₁⁻¹ * h * g₁ * r.out) = QuotientGroup.mk r.out ↔ _
    rw [QuotientGroup.eq]
    constructor
    · intro hk
      refine ⟨(g₁ * r.out)⁻¹ * h * (g₁ * r.out), ?_, by group⟩
      have hinv : (g₁⁻¹ * h * g₁ * r.out)⁻¹ * r.out =
          ((g₁ * r.out)⁻¹ * h * (g₁ * r.out))⁻¹ := by group
      have hk' : ((g₁ * r.out)⁻¹ * h * (g₁ * r.out))⁻¹ ∈ K_v := by rwa [← hinv]
      exact K_v.inv_mem_iff.mp hk'
    · rintro ⟨u, hu, hu_eq⟩
      have hinv : (g₁⁻¹ * h * g₁ * r.out)⁻¹ * r.out = u⁻¹ := by rw [← hu_eq]; group
      rw [hinv]; exact K_v.inv_mem hu
  have e := @MulAction.orbitEquivQuotientStabilizer (splitOrbH₁ F K_v γ₁ γ₂ g₁)
    (GL (Fin 2) (New.LocField v) ⧸ K_v) _ (splitOrbInstAct F K_v γ₁ γ₂ g₁) r
  rw [hstab] at e; exact Nat.card_congr e

lemma splitOrb_orbit_finite {v : New.FinPlace F}
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (hK_comp : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (γ₁ γ₂ g₁ : GL (Fin 2) (New.LocField v)) (r : GL (Fin 2) (New.LocField v) ⧸ K_v) :
    (@MulAction.orbit (splitOrbH₁ F K_v γ₁ γ₂ g₁)
      (GL (Fin 2) (New.LocField v) ⧸ K_v) (splitOrbInstAct F K_v γ₁ γ₂ g₁).toSMul r).Finite := by
  have : DiscreteTopology (GL (Fin 2) (New.LocField v) ⧸ K_v) :=
    QuotientGroup.discreteTopology hK_open
  have himg : @MulAction.orbit (splitOrbH₁ F K_v γ₁ γ₂ g₁)
      (GL (Fin 2) (New.LocField v) ⧸ K_v) (splitOrbInstAct F K_v γ₁ γ₂ g₁).toSMul r =
      (fun x : GL (Fin 2) (New.LocField v) ↦ (g₁⁻¹ * x * g₁) • r) ''
        ((splitOrbH₁ F K_v γ₁ γ₂ g₁ : Subgroup _) : Set (GL (Fin 2) (New.LocField v))) := by
    ext s; constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  rw [himg]
  have heq_f : (fun x : GL (Fin 2) (New.LocField v) ↦ (g₁⁻¹ * x * g₁) • r) =
      fun x ↦ (QuotientGroup.mk (g₁⁻¹ * x * g₁ * r.out) : GL (Fin 2) (New.LocField v) ⧸ K_v) :=
    funext fun x ↦ by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      rfl
  rw [heq_f]
  have hcont : Continuous fun x : GL (Fin 2) (New.LocField v) ↦
      (QuotientGroup.mk (g₁⁻¹ * x * g₁ * r.out) : GL (Fin 2) (New.LocField v) ⧸ K_v) :=
    QuotientGroup.continuous_mk.comp
      (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const)
  exact ((splitOrb_H1_compact F K_v hK_comp γ₁ γ₂ g₁).image hcont).finite_of_discrete

end Lib.HilbertGalois.QBCS
