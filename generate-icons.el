;;; generate-icons.el --- Script to generate Minimail's SVG icons    -*- lexical-binding: t; -*-

;; Copyright (C) 2026  Free Software Foundation, Inc.

;; Author: Augusto Stoffel <arstoffel@gmail.com>

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Code:
(require 'svg)

(make-directory "images/" t)

(let ((style "stroke: currentColor; fill: none;"))

  (let ((svg (svg-create 20 20 :style style)))
    (svg-path svg '((moveto ((5 . 0)))
                    (lineto ((5 . 7)))
                    (elliptical-arc ((3 3 8 10)))
                    (lineto ((15 . 10)))))
    (with-temp-file "images/thread-leaf-terminal.svg"
      (insert (plist-get (cdr (svg-image svg)) :data))))

  (let ((svg (svg-create 20 20 :style style)))
    (svg-line svg 5 0 5 20)
    (svg-line svg 5 10 15 10)
    (with-temp-file "images/thread-leaf-nonterminal.svg"
      (insert (plist-get (cdr (svg-image svg)) :data))))

  (let ((svg (svg-create 20 20 :style style)))
    (with-temp-file "images/thread-parent-terminal.svg"
      (insert (plist-get (cdr (svg-image svg)) :data))))

  (let ((svg (svg-create 20 20 :style style)))
    (svg-polyline svg '((5 . 0) (5 . 20)))
    (with-temp-file "images/thread-parent-nonterminal.svg"
      (insert (plist-get (cdr (svg-image svg)) :data)))))

;;; generate-icons.el ends here
