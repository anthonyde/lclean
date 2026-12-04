/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

namespace Syntax

-- Nameless λ-calculus using de Bruijn indices
inductive Term (τ : Type) : Type
  | var : Nat → Term τ
  | abs : τ → Term τ → Term τ
  | app : Term τ → Term τ → Term τ

prefix:max "#" => Term.var
notation:arg "λ" T ", " t:70 => Term.abs T t
infixl:70 "•" => Term.app
