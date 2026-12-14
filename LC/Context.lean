/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

namespace Context

variable {τ : Type}

-- Typing contexts
inductive Ctx : Nat → Type
  | empty :
    Ctx 0
  | extend {n : Nat} (Γ : Ctx n) (T : τ) :
    Ctx (n + 1)

infixl:60 " ▹ " => Ctx.extend

@[default_instance]
instance : EmptyCollection (@Ctx τ 0) := ⟨.empty⟩

def Ctx.mem {n : Nat} : @Ctx τ n → Fin n → τ
  | extend _ T, 0 => T
  | extend Γ _, ⟨k + 1, hk⟩ => Γ.mem ⟨k, Nat.succ_lt_succ_iff.mp hk⟩

def Ctx.insert {n : Nat} : @Ctx τ n → τ → Fin (n + 1) → @Ctx τ (n + 1)
  | Γ, T, 0 => Γ ▹ T
  | extend Γ' T', T, ⟨i + 1, hi⟩ => Γ'.insert T ⟨i, Nat.succ_lt_succ_iff.mp hi⟩ ▹ T'

notation:65 Γ:arg "[" i "]" => Ctx.mem Γ i
notation:60 "[" Γ " << " T "]" i:arg => Ctx.insert Γ T i

theorem extend_mem_succ {n : Nat} {Γ : Ctx n} {T : τ} {i : Fin n} : (Γ ▹ T)[i.succ] = Γ[i] := rfl

theorem insert_zero {n : Nat} {Γ : Ctx n} {T : τ} : [Γ << T]0 = Γ ▹ T := by
  cases Γ <;> rfl

theorem insert_extend_comm {n : Nat} {Γ : Ctx n} {T T' : τ} {c : Fin (n + 1)} :
    [Γ << T']c ▹ T = [Γ ▹ T << T']c.succ := rfl

-- Looking up the insertion index gives the inserted type
theorem insert_mem {n : Nat} (Γ : Ctx n) {T : τ} {i : Fin (n + 1)} : ([Γ << T]i)[i] = T := by
  induction Γ with
  | empty =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  | extend Γ' T' ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih

-- Looking up an index below the insertion index gives the underlying type
theorem insert_mem_below {n : Nat} {Γ : Ctx n} {T : τ} {i : Fin (n + 1)} {j : Fin n} :
    j.castSucc < i → ([Γ << T]i)[j.castSucc] = Γ[j] := by
  intro h
  induction Γ with
  | empty => exact Fin.elim0 j
  | extend Γ' T' ih =>
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [Fin.castSucc_fin_succ, Fin.succ_lt_succ_iff] at h
        exact ih h

-- Looking up an index above the insertion index gives the underlying type
theorem insert_mem_above {n : Nat} {Γ : Ctx n} {T : τ} {i : Fin (n + 1)} {j : Fin n} :
    i ≤ j.castSucc → ([Γ << T]i)[j.succ] = Γ[j] := by
  intro h
  induction Γ with
  | empty => exact Fin.elim0 j
  | extend Γ' T' ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j =>
        rw [Fin.castSucc_fin_succ, Fin.succ_le_succ_iff] at h
        exact ih h
