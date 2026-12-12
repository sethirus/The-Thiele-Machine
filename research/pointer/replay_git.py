"""Re-run the registered GitHub selection and verify the selected native Git object."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def github(path):
    return json.loads(subprocess.check_output(["gh", "api", path]))


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args])


def audit():
    base = "repos/git/git"
    branch = github(base)["default_branch"]
    query = f"{base}/actions/runs?event=push&branch={branch}&status=completed&created=%3C%3D2026-12-09T00%3A00%3A00Z&per_page=100"
    rows = github(query)["workflow_runs"]
    if not rows:
        raise ValueError("no completed push workflows in the observation window")
    latest = max(r["created_at"] for r in rows)
    page = 1
    while len(rows) == 100 * page and rows[-1]["created_at"] == latest:
        page += 1
        rows.extend(github(query + f"&page={page}")["workflow_runs"])
    run = min((r for r in rows if r["created_at"] == latest), key=lambda r: r["id"])
    jobs = github(f"{base}/actions/runs/{run['id']}/jobs?per_page=100")
    if jobs["total_count"] > len(jobs["jobs"]):
        raise ValueError("additional job pages must be recorded")
    with tempfile.TemporaryDirectory() as tmp:
        git(tmp, "init", "--quiet")
        git(
            tmp,
            "fetch",
            "--quiet",
            "--depth=1",
            "--no-tags",
            "https://github.com/git/git.git",
            run["head_sha"],
        )
        data = git(tmp, "cat-file", "commit", run["head_sha"])
        digest = hashlib.sha1(b"commit " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if digest != run["head_sha"]:
            raise ValueError("native commit object did not match the selected SHA")
    return dict(
        run={
            k: run[k]
            for k in (
                "id",
                "html_url",
                "created_at",
                "name",
                "head_branch",
                "head_sha",
                "conclusion",
            )
        },
        hash_of_native_object=digest,
        stable_ref="564d0252ca632e0264ed670534a51d18a689ef5d",
        jobs=[{k: j[k] for k in ("id", "name", "conclusion", "steps")} for j in jobs["jobs"]],
    )


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
