//! Reading Kani's results and attributing them to proof checks (relies on KANI-1).

use crate::model::CheckRecord;

/// Harness results from `cargo kani` output: (harness path, verified).
pub fn parse(output: &str) -> Vec<(String, bool)> {
    let mut results = Vec::new();
    let mut current: Option<String> = None;
    for line in output.lines() {
        if let Some(rest) = line.strip_prefix("Checking harness ") {
            current = Some(rest.trim_end_matches("...").trim().to_string());
        } else if line.contains("VERIFICATION:- SUCCESSFUL") {
            if let Some(h) = current.take() {
                results.push((h, true));
            }
        } else if line.contains("VERIFICATION:- FAILED")
            && let Some(h) = current.take()
        {
            results.push((h, false));
        }
    }
    results
}

/// The name Kani gives a proof check's harness: its path without the crate.
pub fn harness_name(check: &CheckRecord) -> String {
    match check.module.split_once("::") {
        Some((_, rest)) => format!("{rest}::{}", check.check),
        None => check.check.clone(),
    }
}

/// Fills in proof results for one package's checks. Checks Kani didn't report stay as they were.
pub fn apply(results: &[(String, bool)], checks: &mut [CheckRecord]) {
    for c in checks.iter_mut().filter(|c| c.tier == "proof") {
        let harness = harness_name(c);
        if let Some((_, ok)) = results.iter().find(|(h, _)| *h == harness) {
            c.status = if *ok { "passed" } else { "failed" }.into();
            c.message =
                (!ok).then(|| "Kani found a counterexample; run `cargo kani` for the trace".into());
        }
    }
}
