#!/usr/bin/env bash
# Receives the tagged source archive on stdin inside archlinux:base-devel.
set -euo pipefail

useradd --create-home builder
cd /home/builder
runuser -u builder -- tar -xf -
cd packaging/arch
metadata=$(runuser -u builder -- makepkg --printsrcinfo)
version=$(awk '$1 == "pkgver" {print $3}' <<< "$metadata")
release=$(awk '$1 == "pkgrel" {print $3}' <<< "$metadata")
epoch=$(awk '$1 == "epoch" {print $3}' <<< "$metadata")
if [[ $GITHUB_REF_NAME != "v$version-$release" ]]; then
  echo "Expected v$version-$release for this PKGBUILD, got $GITHUB_REF_NAME" >&2
  exit 1
fi

# Read the package's dependencies without sourcing PKGBUILD as root.
mapfile -t dependencies < <(awk '$1 ~ /^(make)?depends(_x86_64)?$/ {print $3}' <<< "$metadata")
pacman -Syu --needed --noconfirm -- "${dependencies[@]}"
runuser -u builder -- makepkg --noconfirm --nocheck

# The epoch belongs in .PKGINFO. A colon in an uploaded filename is not portable.
fullver="${epoch:+$epoch:}$version-$release"
package="guidance-$fullver-x86_64.pkg.tar.zst"
[[ $(pacman -Qp "$package") == "guidance $fullver" ]]
install -m 0644 "$package" "/out/guidance-$version-$release-x86_64.pkg.tar.zst"
